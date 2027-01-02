"""Random programs full of equal names: -O0, -O2, and a calculation in Python must give the same results.

    python3 tests/fuzz_names.py COMPILER PROGRAMS [SEED]"""
import os,random,re,shutil,subprocess,sys,tempfile
R=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); rama=sys.argv[1]; N=int(sys.argv[2]); seed0=int(sys.argv[3]) if len(sys.argv)>3 else 0
NAMES=["x","y","i","n","xs"]
M=1<<64
def w(v): v%=M; return v-M if v>=M//2 else v
class Gen:
    def __init__(s,seed): s.r=random.Random(seed); s.fns=[]
    def expr(s,env,d,calls):
        r=s.r; k=r.random()
        if d==0 or k<.3: return ("v",r.choice(env)) if env and r.random()<.7 else ("c",r.randint(-9,20))
        if k<.7:
            op=r.choice("+-*%/&^<") 
            a=s.expr(env,d-1,calls)
            b=("c",r.choice([1,2,3,4,7,8,16])) if op in "%/" else ("c",r.randint(0,5)) if op=="<" else s.expr(env,d-1,calls)
            return ("b",op,a,b)
        if k<.8: return ("if",s.expr(env,d-1,calls),r.choice(["<","==",">="]),s.expr(env,d-1,calls),s.expr(env,d-1,calls),s.expr(env,d-1,calls))
        if calls:
            f=r.randrange(calls); return ("call",f,[s.expr(env,d-1,calls) for _ in s.fns[f][0]])
        return ("c",r.randint(-3,9))
    def fn(s,idx):
        r=s.r; ps=r.sample(NAMES[:4],r.randint(1,3)); env=list(ps); body=[]; mut=set()
        for _ in range(r.choice([0,0,1,1,2,3])):
            if mut and r.random()<.35: body.append(("set",r.choice(sorted(mut)),s.expr(env,2,0 if r.random()<.5 else idx))); continue
            n=r.choice(NAMES[:4]); e=s.expr(env,r.choice([1,1,2]),idx if r.random()<.5 else 0); m=r.random()<.25
            body.append(("mut" if m else "let",n,e)); mut.discard(n)
            if m: mut.add(n)
            if n not in env: env.append(n)
        if r.random()<.25: # a function with a loop, which is not expanded
            n=r.choice(NAMES[:4]); lim=r.choice([3,4,8,9]); lo=r.choice([0,0,-3,1]); acc=r.choice([q for q in NAMES[:4] if q!=n])
            body.append(("mut",acc,("c",r.randint(-2,5)))); 
            e2=env+[acc,n]; body.append(("for",n,lo,lim,acc,s.expr(e2,2,idx),r.choice([None,(r.choice([q for q in NAMES[:4] if q!=acc]),s.expr(e2,1,idx))])))
            if acc not in env: env.append(acc)
        ret=s.expr(env,r.choice([0,1,1,2]),idx)
        for q,n in enumerate(env): ret=("b",r.choice("+-^"),ret,("b","*",("v",n),("c",[3,5,7,11,13][q])) if r.random()<.6 else ("v",n))
        s.fns.append((ps,body,ret))
def show(e):
    k=e[0]
    if k=="v": return e[1]
    if k=="c": return str(e[1]) if e[1]>=0 else f"({e[1]})"
    if k=="b": return f"({show(e[2])} {'<<' if e[1]=='<' else e[1]} {show(e[3])})"
    if k=="if": return f"(if {show(e[1])} {e[2]} {show(e[3])} {{ {show(e[4])} }} else {{ {show(e[5])} }})"
    return f"f{e[1]}({', '.join(map(show,e[2]))})"
def ev(g,e,env,fuel):
    fuel[0]-=1
    if fuel[0]<0: raise TimeoutError
    k=e[0]
    if k=="v": return env[e[1]]
    if k=="c": return e[1]
    if k=="if":
        a,b=ev(g,e[1],env,fuel),ev(g,e[3],env,fuel); c={"<":a<b,"==":a==b,">=":a>=b}[e[2]]
        return ev(g,e[4] if c else e[5],env,fuel)
    if k=="call": return run(g,e[1],[ev(g,a,env,fuel) for a in e[2]],fuel)
    a,b=ev(g,e[2],env,fuel),ev(g,e[3],env,fuel); o=e[1]
    if o in "/%":
        q=abs(a)//abs(b); q=q if (a<0)==(b<0) else -q; return w(q) if o=="/" else w(a-q*b)
    return w({"+":a+b,"-":a-b,"*":a*b,"&":a&b,"^":a^b,"<":a<<b if o=="<" else 0}[o])
def run(g,f,args,fuel):
    ps,body,ret=g.fns[f]; env=dict(zip(ps,args))
    for st in body:
        if st[0]=="for":
            _,n,lo,hi,acc,e,inner=st
            for i in range(lo,hi):
                inn=dict(env); inn[n]=i
                if inner: inn[inner[0]]=ev(g,inner[1],inn,fuel)
                env[acc]=w(env[acc]+ev(g,e,inn,fuel))
        else: env[st[1]]=ev(g,st[2],env,fuel)
    return ev(g,ret,env,fuel)
def text(g,name):
    o=[]
    for i,(ps,body,ret) in enumerate(g.fns):
        L=[f"fn {name}f{i}({', '.join(p+': i64' for p in ps)}) -> i64 {{"]
        for st in body:
            if st[0]=="set": L.append(f"    {st[1]} = {show(st[2])}")
            elif st[0]=="for":
                _,n,lo,hi,acc,e,inner=st; L.append(f"    for {n} in {lo}..{hi} {{")
                if inner: L.append(f"        let {inner[0]}: i64 = {show(inner[1])}")
                L.append(f"        {acc} += {show(e)}\n    }}")
            else: L.append(f"    {st[0]} {st[1]}: i64 = {show(st[2])}")
        L.append(f"    return {show(ret)}\n}}\n"); o.append("\n".join(L))
    return re.sub(r"\bf(\d+)\(",lambda m:f"{name}f{m.group(1)}(","\n".join(o).replace(f"{name}f","@@")).replace("@@",f"{name}f")
def main():
    bad=0; total=0; d=tempfile.mkdtemp()
    for block in range(0,N,40):
        src=[];want=[];calls=[]
        for s in range(seed0+block,seed0+block+40):
            g=Gen(s)
            for i in range(g.r.randint(2,6)): g.fn(i)
            f=len(g.fns)-1
            for _ in range(3):
                a=[g.r.randint(-20,20) for _ in g.fns[f][0]]
                try: v=run(g,f,a,[20000])
                except TimeoutError: continue
                c=", ".join(map(str,a)); z=", ".join(f"z + {q}" if q>=0 else f"z - {-q}" for q in a); n=len(want)
                src.append(f"fn call{n}() -> i64 {{ return p{s}f{f}({c}) }}\n\nfn call{n+1}(z: i64) -> i64 {{ return p{s}f{f}({z}) }}\n")
                calls.append(f"    println(f\"{{call{n}()}}\")\n    println(f\"{{call{n+1}(z)}}\")"); want+=[(s,a,v)]*2
            src.append(text(g,f"p{s}"))
        open(d+"/p.rama","w").write("\n".join(src)+"\nfn main(args: Vec<str>) {\n    let z = args.len()\n"+"\n".join(calls)+"\n}\n")
        for o in ("-O0","-O2"):
            r=subprocess.run([rama,"build",o,"--allow-unformatted",d+"/p.rama","-o",d+"/p"],capture_output=True,text=True,env={**os.environ,"RAMA_HOME":R},timeout=100)
            if r.returncode: print("does not compile",block,[l for l in (r.stdout+r.stderr).split("\n") if "error" in l][:3]); return 2
            out=subprocess.run([d+"/p"],capture_output=True,text=True,timeout=60).stdout.split()
            total+=len(want)
            for k,((s,a,v),got) in enumerate(zip(want,out)):
                if int(got)!=v:
                    bad+=1
                    if bad<=4: print(o,"program",s,a,"constant" if k%2==0 else "variable","want",v,"got",got)
            if len(out)!=len(want): bad+=1; print(o,"lines",len(out),len(want))
    shutil.rmtree(d)
    print(f"{total} results, {bad} wrong"); return bad>0
if __name__=="__main__": sys.exit(main())
