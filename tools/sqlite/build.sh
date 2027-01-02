#!/bin/sh
# Builds sqlite3.o, which `rama build --static` puts into a program, and keeps it in ~/.cache/rama/c.
# It gets SQLite, and the math functions of musl, from their own sites and checks that they are the files expected.
# Needs curl, tar, sha256sum, and a C compiler. Linux on x86-64.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out="${HOME}/.cache/rama/c"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

get() { # URL SHA-256 FOLDER
    curl -fsSL --retry 2 -o "$work/$3.tar.gz" "$1"
    echo "$2  $work/$3.tar.gz" | sha256sum -c --quiet
    mkdir "$work/$3"
    tar -xzf "$work/$3.tar.gz" -C "$work/$3" --strip-components 1
}
get https://www.sqlite.org/2026/sqlite-autoconf-3550000.tar.gz 1d9c4569215c99f8e8e1c4a8aa405a89105de45bb1ce010a6bfba9dfa74049e8 sqlite
get https://musl.libc.org/releases/musl-1.2.5.tar.gz a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4 musl

cd "$work"
flags="-O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -fno-unwind-tables -fcf-protection=none -ffunction-sections -fdata-sections -U_FORTIFY_SOURCE -fno-tree-loop-distribute-patterns -w"

# One connection belongs to one task, so SQLite needs no lock for each (THREADSAFE=2).
# shellcheck disable=SC2086
cc $flags -DSQLITE_THREADSAFE=2 -DSQLITE_OMIT_LOAD_EXTENSION -DSQLITE_DEFAULT_MEMSTATUS=0 -DSQLITE_DQS=0 \
    -DSQLITE_TEMP_STORE=3 -DSQLITE_OMIT_LOCALTIME -DSQLITE_ENABLE_FTS5 -DSQLITE_ENABLE_RTREE \
    -DSQLITE_ENABLE_COLUMN_METADATA -DSQLITE_ENABLE_MATH_FUNCTIONS -DHAVE_MALLOC_USABLE_SIZE -DHAVE_FDATASYNC \
    -c sqlite/sqlite3.c -o sqlite.o
# shellcheck disable=SC2086
cc $flags -c "$here/system.c" -o system.o

mkdir -p math musl/obj/include/bits
sed -f musl/tools/mkalltypes.sed musl/arch/x86_64/bits/alltypes.h.in musl/include/alltypes.h.in > musl/obj/include/bits/alltypes.h
for f in acos asin atan atan2 ceil cos exp floor fmod log log10 log2 pow sin sqrt tan trunc acosh asinh atanh cosh sinh \
    tanh fabs __sin __cos __tan __rem_pio2 __rem_pio2_large __expo2 expm1 log1p exp_data log_data log2_data pow_data \
    sqrt_data __math_divzero __math_invalid __math_oflow __math_uflow __math_xflow scalbn; do
    # shellcheck disable=SC2086
    cc -std=c99 -nostdinc $flags -D_XOPEN_SOURCE=700 -Imusl/arch/x86_64 -Imusl/arch/generic -Imusl/src/include \
        -Imusl/src/internal -Imusl/obj/include -Imusl/include -c "musl/src/math/$f.c" -o "math/$f.o"
done
ld -r sqlite.o system.o math/*.o -o sqlite3.o
mkdir -p "$out"
mv sqlite3.o "$out/sqlite3.o"
echo "$out/sqlite3.o"
