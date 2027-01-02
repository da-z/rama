/* What SQLite needs from the C library, written on top of Linux for x86-64, so that a program with SQLite inside needs no
   library at all. Threads may use it: memory has a lock, and `errno` belongs to the thread. */
#include <errno.h>
#include <pthread.h>
#include <stddef.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <time.h>

typedef unsigned char u8;
typedef unsigned long u64;

static long call(long n, long a, long b, long c, long d, long e, long f) {
    long r;
    register long r10 __asm__("r10") = d, r8 __asm__("r8") = e, r9 __asm__("r9") = f;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9) : "rcx", "r11", "memory");
    return r;
}

/* --- Errors: one number for each thread, found by its id. Only a failure looks it up. --- */
static int errors[4096];
int *__errno_location(void) { return &errors[call(186, 0, 0, 0, 0, 0, 0) & 4095]; }
static long done(long r) {
    if (r < 0 && r > -4096) { *__errno_location() = -r; return -1; }
    return r;
}

/* --- Files --- */
int open64(const char *p, int flags, int mode) { return done(call(2, (long)p, flags, mode, 0, 0, 0)); }
int close(int fd) { return done(call(3, fd, 0, 0, 0, 0, 0)); }
long read(int fd, void *b, size_t n) { return done(call(0, fd, (long)b, n, 0, 0, 0)); }
long write(int fd, const void *b, size_t n) { return done(call(1, fd, (long)b, n, 0, 0, 0)); }
long pread64(int fd, void *b, size_t n, long at) { return done(call(17, fd, (long)b, n, at, 0, 0)); }
long pwrite64(int fd, const void *b, size_t n, long at) { return done(call(18, fd, (long)b, n, at, 0, 0)); }
int stat64(const char *p, struct stat64 *s) { return done(call(4, (long)p, (long)s, 0, 0, 0, 0)); }
int fstat64(int fd, struct stat64 *s) { return done(call(5, fd, (long)s, 0, 0, 0, 0)); }
int lstat64(const char *p, struct stat64 *s) { return done(call(6, (long)p, (long)s, 0, 0, 0, 0)); }
int fcntl64(int fd, int cmd, long arg) { return done(call(72, fd, cmd, arg, 0, 0, 0)); }
int fsync(int fd) { return done(call(74, fd, 0, 0, 0, 0, 0)); }
int fdatasync(int fd) { return done(call(75, fd, 0, 0, 0, 0, 0)); }
int ftruncate64(int fd, long n) { return done(call(77, fd, n, 0, 0, 0, 0)); }
int access(const char *p, int mode) { return done(call(21, (long)p, mode, 0, 0, 0, 0)); }
int unlink(const char *p) { return done(call(87, (long)p, 0, 0, 0, 0, 0)); }
int mkdir(const char *p, mode_t mode) { return done(call(83, (long)p, mode, 0, 0, 0, 0)); }
int rmdir(const char *p) { return done(call(84, (long)p, 0, 0, 0, 0, 0)); }
int fchmod(int fd, mode_t mode) { return done(call(91, fd, mode, 0, 0, 0, 0)); }
int fchown(int fd, uid_t u, gid_t g) { return done(call(93, fd, u, g, 0, 0, 0)); }
long readlink(const char *p, char *b, size_t n) { return done(call(89, (long)p, (long)b, n, 0, 0, 0)); }
char *getcwd(char *b, size_t n) { return done(call(79, (long)b, n, 0, 0, 0, 0)) < 0 ? 0 : b; }
int utimes(const char *p, const struct timeval t[2]) { return done(call(235, (long)p, (long)t, 0, 0, 0, 0)); }
void *mmap64(void *a, size_t n, int prot, int flags, int fd, long at) { return (void *)done(call(9, (long)a, n, prot, flags, fd, at)); }
int munmap(void *a, size_t n) { return done(call(11, (long)a, n, 0, 0, 0, 0)); }
void *mremap(void *a, size_t old, size_t n, int flags, ...) { return (void *)done(call(25, (long)a, old, n, flags, 0, 0)); }

/* --- The process and time --- */
pid_t getpid(void) { return call(39, 0, 0, 0, 0, 0, 0); }
uid_t geteuid(void) { return call(107, 0, 0, 0, 0, 0, 0); }
long sysconf(int name) { return name == 30 ? 4096 : -1; } /* _SC_PAGESIZE */
char *getenv(const char *name) { (void)name; return 0; }
int nanosleep(const struct timespec *t, struct timespec *left) { return done(call(35, (long)t, (long)left, 0, 0, 0, 0)); }
int gettimeofday(struct timeval *t, void *zone) { (void)zone; return done(call(96, (long)t, 0, 0, 0, 0, 0)); }
time_t time(time_t *out) { long t = call(201, 0, 0, 0, 0, 0, 0); if (out) *out = t; return t; }
char *strerror(int e) { (void)e; return "system error"; }

/* --- Bytes and texts --- */
typedef long long wide __attribute__((vector_size(16), aligned(1), may_alias));
#define PART(T) { T first = *(const T *)b, last = *(const T *)(b + n - sizeof(T)); *(T *)a = first; *(T *)(a + n - sizeof(T)) = last; return to; }
typedef u64 __attribute__((aligned(1), may_alias)) part8;
typedef unsigned __attribute__((aligned(1), may_alias)) part4;
typedef unsigned short __attribute__((aligned(1), may_alias)) part2;
/* Both ends of a short piece are copied with one read and one write each; they may overlap. */
void *memmove(void *to, const void *from, size_t n) {
    u8 *a = to; const u8 *b = from;
    if (n <= 16) {
        if (n >= 8) PART(part8)
        if (n >= 4) PART(part4)
        if (n >= 2) PART(part2)
        if (n) *a = *b;
        return to;
    }
    if (n <= 32) PART(wide)
    if (a <= b || a >= b + n) {
        if (n >= 1024 && (a + 64 <= b || a >= b + n)) { __asm__ volatile("rep movsb" : "+D"(a), "+S"(b), "+c"(n) : : "memory"); return to; }
        wide last = *(const wide *)(b + n - 16);
        u8 *end = a + n - 16;
        for (; a < end; a += 16, b += 16) *(wide *)a = *(const wide *)b;
        *(wide *)end = last;
        return to;
    }
    wide first = *(const wide *)b;
    for (size_t k = n; k > 16; k -= 16) *(wide *)(a + k - 16) = *(const wide *)(b + k - 16);
    *(wide *)a = first;
    return to;
}
void *memcpy(void *restrict to, const void *restrict from, size_t n) { return memmove(to, from, n); }
void *memset(void *to, int c, size_t n) {
    u8 *a = to;
    if (n < 16) { while (n--) { a[n] = c; __asm__ volatile(""); } return to; }
    if (n >= 512) { __asm__ volatile("rep stosb" : "+D"(a), "+c"(n) : "a"(c) : "memory"); return to; }
    u64 x = (u8)c * 0x0101010101010101ul;
    wide w = {x, x};
    for (size_t k = 0; k + 16 <= n; k += 16) *(wide *)(a + k) = w;
    *(wide *)(a + n - 16) = w;
    return to;
}
int memcmp(const void *x, const void *y, size_t n) {
    const u8 *a = x, *b = y;
    while (n >= 8) {
        u64 p, q;
        __builtin_memcpy(&p, a, 8); __builtin_memcpy(&q, b, 8);
        if (p != q) { p = __builtin_bswap64(p); q = __builtin_bswap64(q); return p < q ? -1 : 1; }
        a += 8; b += 8; n -= 8;
    }
    for (; n; n--, a++, b++) if (*a != *b) return *a - *b;
    return 0;
}
void *memchr(const void *s, int c, size_t n) { const u8 *p = s; for (; n; n--, p++) if (*p == (u8)c) return (void *)p; return 0; }
size_t strlen(const char *s) { size_t n = 0; while (s[n]) { n++; __asm__ volatile(""); } return n; }
int strcmp(const char *a, const char *b) { while (*a && *a == *b) { a++; b++; } return (u8)*a - (u8)*b; }
int strncmp(const char *a, const char *b, size_t n) { for (; n && *a && *a == *b; n--) { a++; b++; } return n ? (u8)*a - (u8)*b : 0; }
char *strchr(const char *s, int c) { for (;; s++) { if (*s == (char)c) return (char *)s; if (!*s) return 0; } }
char *strrchr(const char *s, int c) { const char *r = 0; for (;; s++) { if (*s == (char)c) r = s; if (!*s) return (char *)r; } }
size_t strspn(const char *s, const char *set) { size_t n = 0; while (s[n] && strchr(set, s[n])) n++; return n; }
size_t strcspn(const char *s, const char *set) { size_t n = 0; while (s[n] && !strchr(set, s[n])) n++; return n; }

/* --- Locks, as the three functions of pthreads that SQLite uses need them. `owner` is the id of a thread. --- */
struct lock { int word; int owner; int depth; int recursive; };
_Static_assert(sizeof(struct lock) <= sizeof(pthread_mutex_t), "a lock fits");
static void take(int *word) { /* 0 free, 1 taken, 2 taken and somebody waits */
    int seen = 0;
    if (__atomic_compare_exchange_n(word, &seen, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return;
    while (__atomic_exchange_n(word, 2, __ATOMIC_ACQUIRE)) call(202, (long)word, 128, 2, 0, 0, 0);
}
static void give(int *word) { if (__atomic_exchange_n(word, 0, __ATOMIC_RELEASE) == 2) call(202, (long)word, 129, 1, 0, 0, 0); }
int pthread_mutexattr_init(pthread_mutexattr_t *a) { *(int *)a = 0; return 0; }
int pthread_mutexattr_settype(pthread_mutexattr_t *a, int kind) { *(int *)a = kind == PTHREAD_MUTEX_RECURSIVE; return 0; }
int pthread_mutexattr_destroy(pthread_mutexattr_t *a) { (void)a; return 0; }
int pthread_mutex_init(pthread_mutex_t *m, const pthread_mutexattr_t *a) {
    struct lock *l = (struct lock *)m;
    *l = (struct lock){0, 0, 0, a ? *(const int *)a : 0};
    return 0;
}
int pthread_mutex_destroy(pthread_mutex_t *m) { (void)m; return 0; }
int pthread_mutex_lock(pthread_mutex_t *m) {
    struct lock *l = (struct lock *)m;
    if (!l->recursive) { take(&l->word); return 0; }
    int me = call(186, 0, 0, 0, 0, 0, 0);
    if (__atomic_load_n(&l->owner, __ATOMIC_RELAXED) == me) { l->depth++; return 0; }
    take(&l->word);
    __atomic_store_n(&l->owner, me, __ATOMIC_RELAXED);
    l->depth = 1;
    return 0;
}
int pthread_mutex_trylock(pthread_mutex_t *m) {
    struct lock *l = (struct lock *)m;
    int me = l->recursive ? call(186, 0, 0, 0, 0, 0, 0) : 0, seen = 0;
    if (me && __atomic_load_n(&l->owner, __ATOMIC_RELAXED) == me) { l->depth++; return 0; }
    if (!__atomic_compare_exchange_n(&l->word, &seen, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return EBUSY;
    __atomic_store_n(&l->owner, me, __ATOMIC_RELAXED);
    l->depth = 1;
    return 0;
}
int pthread_mutex_unlock(pthread_mutex_t *m) {
    struct lock *l = (struct lock *)m;
    if (l->recursive) {
        if (--l->depth) return 0;
        __atomic_store_n(&l->owner, 0, __ATOMIC_RELAXED);
    }
    give(&l->word);
    return 0;
}

/* --- Memory: lists of free pieces in sizes that grow by a quarter; large pieces come from the system. --- */
#define HEAD 16
#define LARGE (1 << 20)
static int memory_lock;
static void *spare[96];
static u8 *fresh, *fresh_end;
static int class_of(size_t n, size_t *size) { /* of a piece with its head */
    if (n <= 128) { *size = (n + 15) & ~15ul; return *size / 16; }
    int top = 63 - __builtin_clzl(n - 1);
    size_t step = 1ul << (top - 2);
    *size = (n + step - 1) & ~(step - 1);
    return 8 + (top - 7) * 4 + (*size - (1ul << top)) / step;
}
void *malloc(size_t n) {
    size_t size;
    if (n > LARGE - HEAD) {
        size = (n + HEAD + 4095) & ~4095ul;
        u8 *p = mmap64(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED) return 0;
        *(size_t *)p = size;
        return p + HEAD;
    }
    int k = class_of(n + HEAD, &size);
    take(&memory_lock);
    u8 *p = spare[k];
    if (p) spare[k] = *(void **)(p + HEAD);
    else {
        if ((size_t)(fresh_end - fresh) < size) {
            size_t room = 4 * LARGE;
            u8 *q = mmap64(0, room, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (q == MAP_FAILED) { give(&memory_lock); return 0; }
            fresh = q; fresh_end = q + room;
        }
        p = fresh;
        fresh += size;
    }
    give(&memory_lock);
    *(size_t *)p = size;
    return p + HEAD;
}
void free(void *at) {
    if (!at) return;
    u8 *p = (u8 *)at - HEAD;
    size_t size = *(size_t *)p, same;
    if (size > LARGE) { munmap(p, size); return; }
    int k = class_of(size, &same);
    take(&memory_lock);
    *(void **)at = spare[k];
    spare[k] = p;
    give(&memory_lock);
}
void *realloc(void *at, size_t n) {
    if (!at) return malloc(n);
    size_t have = *(size_t *)((u8 *)at - HEAD) - HEAD;
    if (have > LARGE - HEAD && n > LARGE - HEAD) { /* the system moves large pieces without copying */
        size_t size = (n + HEAD + 4095) & ~4095ul;
        u8 *p = mremap((u8 *)at - HEAD, have + HEAD, size, 1);
        if (p == MAP_FAILED) return 0;
        *(size_t *)p = size;
        return p + HEAD;
    }
    if (n <= have) return at;
    void *q = malloc(n);
    if (!q) return 0;
    memcpy(q, at, n < have ? n : have);
    free(at);
    return q;
}
size_t malloc_usable_size(void *at) { return at ? *(size_t *)((u8 *)at - HEAD) - HEAD : 0; }
