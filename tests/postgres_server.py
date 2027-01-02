"""A PostgreSQL server for `tests/test_postgres.rama`, which plays back what PostgreSQL 18 answered.

The login uses new random numbers each time, so the server does it for real. Everything after it must be byte for byte
what was recorded. To record again, with a real server at ADDRESS:

    python3 tests/postgres_server.py "stage1/rama run tests/test_postgres.rama" postgres://user:password@127.0.0.1:5432/db
"""
import base64, hashlib, hmac, json, os, re, shlex, socket, subprocess, sys, threading

SESSION = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures", "postgres_session.json")


def message(kind, body):
    return kind + (len(body) + 4).to_bytes(4, "big") + body


def read(conn, n):
    data = b""
    while len(data) < n:
        more = conn.recv(n - len(data))
        if not more: raise EOFError(f"the client left after {data!r}")
        data += more
    return data


def read_message(conn):
    head = read(conn, 5)
    return head[:1], read(conn, int.from_bytes(head[1:], "big") - 4)


def log_in(conn, password, trick=""):
    """SCRAM-SHA-256 from the side of the server. `trick` breaks one rule, which the client must notice."""
    read(conn, int.from_bytes(read(conn, 4), "big") - 4)
    if trick == "plain": conn.sendall(message(b"R", (3).to_bytes(4, "big"))); return read_message(conn)
    conn.sendall(message(b"R", (10).to_bytes(4, "big") + b"SCRAM-SHA-256\0\0"))
    _, body = read_message(conn)
    assert body.startswith(b"SCRAM-SHA-256\0"), body
    first = body[18:].decode().removeprefix("n,,")
    salt, rounds = b"0123456789abcdef", 4096
    nonce = first.split("r=")[1] + "server"
    challenge = f"r={'x' + nonce if trick == 'nonce' else nonce},s={base64.b64encode(salt).decode()},i={rounds}"
    conn.sendall(message(b"R", (11).to_bytes(4, "big") + challenge.encode()))
    _, body = read_message(conn)
    last, proof = body.decode().split(",p=")
    key = hashlib.pbkdf2_hmac("sha256", password.encode(), salt, rounds)
    sign = lambda k, m: hmac.new(k, m, "sha256").digest()
    client_key = sign(key, b"Client Key")
    everything = f"{first},{challenge},{last}".encode()
    want = bytes(a ^ b for a, b in zip(client_key, sign(hashlib.sha256(client_key).digest(), everything)))
    assert last == f"c=biws,r={nonce}"
    if base64.b64decode(proof) != want:
        conn.sendall(message(b"E", b"SFATAL\0C28P01\0Mpassword authentication failed\0\0")); return None
    if trick == "skip": conn.sendall(message(b"R", bytes(4))); return None
    signature = sign(sign(key, b"Server Key"), everything if trick != "signature" else b"x")
    conn.sendall(message(b"R", (12).to_bytes(4, "big") + b"v=" + base64.b64encode(signature)) + message(b"R", bytes(4)) + message(b"Z", b"I"))
    return None


def serve(password, trick="", session=()):
    """Starts a server for one client. Returns its port and a list that gets what went wrong."""
    listener = socket.create_server(("127.0.0.1", 0))
    listener.settimeout(20)
    problems = []

    def run():
        try:
            conn, _ = listener.accept()
            conn.settimeout(20)
            with conn:
                conn.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                sent = log_in(conn, password, trick)
                if sent: problems.append(sent)
                for i, (who, text) in enumerate(session):
                    data = text.encode("latin-1")
                    if who == "client":
                        got = read(conn, len(data))
                        if got != data: problems.append(f"step {i}: {got!r} is not {data!r}"); return
                    else: # in pieces that end anywhere
                        for at in range(0, len(data), 97 + i): conn.sendall(data[at:at + 97 + i])
                if trick: conn.recv(1)
        except (EOFError, OSError, AssertionError) as e: problems.append(repr(e))
        finally: listener.close()
    thread = threading.Thread(target=run, daemon=True)
    thread.start()
    return listener.getsockname()[1], problems, thread


def record(command, address):
    """Runs the program against a real server through this process and keeps what both sides say after the login."""
    user, password, host, port, database = re.fullmatch(r"postgres://(.*):(.*)@(.*):(\d+)/(.*)", address).groups()
    listener = socket.create_server(("127.0.0.1", 0))
    url = f"postgres://{user}:{password}@127.0.0.1:{listener.getsockname()[1]}/{database}"
    program = subprocess.Popen(shlex.split(command) + [url], stdin=subprocess.DEVNULL)
    client, _ = listener.accept()
    server = socket.create_connection((host, int(port)))
    session, ready = [], False
    import select
    while True:
        done = False
        for s in select.select([client, server], [], [], 20)[0]:
            data = s.recv(65536)
            if not data: done = True; break
            (server if s is client else client).sendall(data)
            if not ready: # the login ends with the first `ReadyForQuery`
                ready = s is server and data.endswith(b"Z\0\0\0\x05I")
                continue
            who = "client" if s is client else "server"
            if session and session[-1][0] == who: session[-1][1] += data.decode("latin-1")
            else: session.append([who, data.decode("latin-1")])
        if done: break
    assert program.wait(20) == 0
    with open(SESSION, "w") as f: f.write("[\n" + ",\n".join(json.dumps(s) for s in session) + "\n]\n")
    print(f"{len(session)} steps in {SESSION}")


if __name__ == "__main__": record(sys.argv[1], sys.argv[2])
