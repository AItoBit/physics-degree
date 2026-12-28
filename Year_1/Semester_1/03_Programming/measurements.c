/* C17. Run with assertions enabled. */
#ifdef NDEBUG
#error "Build this example without NDEBUG."
#endif
#include <assert.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* 1. A clock in four ticks */
static unsigned whole_seconds(unsigned ticks) {
    return ticks / 4u;
}

/* 2. Choosing a representation */
static int centre(unsigned code) {
    int raw = (int)code;
    return raw - 512;
}

/* 3. A switch that remembers */
static bool lamp(bool previous, unsigned x) {
    if (x >= 8u) return true;
    if (x <= 5u) return false;
    return previous;
}

/* 4. A contract for addition */
static unsigned add_events(unsigned n, unsigned delta) {
    unsigned room = 65535u - n;
    return delta > room ? 65535u : n + delta;
}

/* 5. A loop with a certificate */
static unsigned leftover(unsigned ticks) {
    while (ticks >= 4u) {
        ticks -= 4u;
    }
    return ticks;
}

/* 6. Arrays and a missing sample */
static bool sample(const unsigned a[], size_t n,
                   size_t i, unsigned *out) {
    if (i >= n) return false;
    *out = a[i];
    return true;
}

/* 7. Exchanging values through pointers */
static void exchange(unsigned *a, unsigned *b) {
    unsigned saved = *a;
    *a = *b;
    *b = saved;
}

/* 8. Counting threshold hits */
static size_t hits(const unsigned *a, size_t n, unsigned cut) {
    size_t count = 0;
    for (size_t i = 0; i < n; ++i)
        if (a[i] >= cut) ++count;
    return count;
}

/* 9. Records that combine */
typedef struct { size_t yes, all; } Run;

static Run combine(Run a, Run b) {
    Run r = {a.yes + b.yes, a.all + b.all};
    return r;
}

/* 10. One word, two channels */
static unsigned packet(unsigned hi, unsigned lo) {
    return (hi << 4u) | lo;
}
static unsigned upper(unsigned word) { return word >> 4u; }
static unsigned lower(unsigned word) { return word & 15u; }

/* 11. A string needs a boundary */
static size_t label_size(const char *s, size_t n) {
    for (size_t i = 0; i < n; ++i)
        if (s[i] == '\0') return i;
    return n;
}

/* 12. Decoding decimal text */
static bool decimal_pair(const char *s, unsigned *out) {
    if (s[0] < '0' || s[0] > '9') return false;
    if (s[1] < '0' || s[1] > '9') return false;
    *out = 10u * (unsigned)(s[0] - '0')
         + (unsigned)(s[1] - '0');
    return true;
}

/* 13. A file is a sequence of attempts */
typedef enum { READY, FINISHED, BROKEN } Status;

static Status read_pair(FILE *in, unsigned *out) {
    int a = fgetc(in);
    if (a == EOF) return ferror(in) ? BROKEN : FINISHED;
    int b = fgetc(in);
    if (b == EOF) return BROKEN;
    if (a < '0' || a > '9' || b < '0' || b > '9')
        return BROKEN;
    char pair[2] = {(char)a, (char)b};
    return decimal_pair(pair, out) ? READY : BROKEN;
}

/* 14. Storage lifetime and ownership */
static unsigned *new_run(size_t n) {
    unsigned *p;
    if (n == 0 || n > SIZE_MAX / sizeof *p) return NULL;
    p = malloc(n * sizeof *p);
    if (p == NULL) return NULL;
    for (size_t i = 0; i < n; ++i) p[i] = 0u;
    return p;
}

/* 15. Passing behaviour as data */
typedef unsigned (*Rule)(unsigned);

static unsigned triple(unsigned x) { return 3u * x; }

static void transform(unsigned *a, size_t n, Rule f) {
    for (size_t i = 0; i < n; ++i) a[i] = f(a[i]);
}

/* 16. Recursion and a search boundary */
static size_t quiet(const unsigned *a, size_t n) {
    if (n == 0 || *a != 0u) return 0;
    return 1u + quiet(a + 1, n - 1);
}

/* 17. Quantization before floating point */
static double in_metres_per_second(unsigned ticks) {
    return (double)ticks / 8.0;
}

static unsigned round_speed(unsigned ticks) {
    return (ticks + 4u) / 8u;
}

/* 18. One second of motion */
static unsigned doubled_step(unsigned u, unsigned v) {
    return u + v;
}

/* 19. From a pair to a whole trajectory */
static unsigned doubled_path(const unsigned *v, size_t n) {
    unsigned sum = 0;
    for (size_t i = 1; i < n; ++i)
        sum += doubled_step(v[i - 1], v[i]);
    return sum;
}

/* 20. A distance report with an error budget */
static bool report(const unsigned *t, size_t n, unsigned *out) {
    if (n == 0 || n > 8) return false;
    unsigned v[8];
    for (size_t i = 0; i < n; ++i) {
        if (t[i] > 32767u) return false;
        v[i] = round_speed(t[i]);
    }
    *out = doubled_path(v,n);
    return true;
}

int main(void) {
    /* 1. A clock in four ticks */
    {
        assert(whole_seconds(11) == 2u);
        assert(whole_seconds(12) == 3u);
    }
    /* 2. Choosing a representation */
    {
        assert(centre(0) == -512 && centre(1023) == 511);
        assert(centre(480) == -32 && centre(510) == -2);
    }
    /* 3. A switch that remembers */
    {
        bool state = false;
        state = lamp(state, 7); assert(!state);
        state = lamp(state, 8); assert(state);
        state = lamp(state, 6); assert(state);
        state = lamp(state, 5); assert(!state);
    }
    /* 4. A contract for addition */
    {
        assert(add_events(65530, 5) == 65535);
        assert(add_events(65530, 6) == 65535);
        assert(add_events(65535, UINT_MAX) == 65535);
    }
    /* 5. A loop with a certificate */
    {
        assert(leftover(0) == 0u && leftover(11) == 3u);
        for (unsigned t = 0; t < 200; ++t) assert(leftover(t) == t % 4u);
    }
    /* 6. Arrays and a missing sample */
    {
        unsigned a[] = {4,0,9}, out = 11;
        assert(sample(a, 3, 1, &out) && out == 0);
        out = 23;
        assert(!sample(a, 3, 3, &out) && out == 23);
    }
    /* 7. Exchanging values through pointers */
    {
        unsigned x = 3, y = 8;
        exchange(&x,&y); assert(x == 8 && y == 3);
        exchange(&x,&x); assert(x == 8);
        exchange(&x,&y); assert(x == 3 && y == 8);
    }
    /* 8. Counting threshold hits */
    {
        unsigned a[] = {3, 5, 5, 2, 7};
        assert(hits(a,5,5) == 3 && hits(a,5,6) == 1);
        assert(hits(a,2,5) + hits(a+2,3,5) == hits(a,5,5));
    }
    /* 9. Records that combine */
    {
        Run a = {1,1}, b = {0,9};
        Run r = combine(a,b);
        assert(r.yes == 1 && r.all == 10);
    }
    /* 10. One word, two channels */
    {
        for (unsigned i = 0; i < 16; ++i)
            for (unsigned j = 0; j < 16; ++j) {
                unsigned p = packet(i,j);
                assert(p < 256 && upper(p) == i && lower(p) == j);
            }
    }
    /* 11. A string needs a boundary */
    {
        char s[] = {'U','V','\0','Z'};
        assert(label_size(s, sizeof s) == 2);
        assert(label_size(s, 2) == 2 && label_size(s, 0) == 0);
    }
    /* 12. Decoding decimal text */
    {
        unsigned v = 105;
        assert(!decimal_pair("7X",&v) && v == 105);
        assert(decimal_pair("07",&v) && v == 7);
        assert(decimal_pair("99",&v) && v == 99);
    }
    /* 13. A file is a sequence of attempts */
    {
        FILE *f = tmpfile();
        assert(f != NULL);
        assert(fputs("07129",f) >= 0);
        rewind(f);
        unsigned v = 0;
        assert(read_pair(f,&v) == READY && v == 7);
        assert(read_pair(f,&v) == READY && v == 12);
        assert(read_pair(f,&v) == BROKEN && v == 12);
        assert(fclose(f) == 0);
        f = tmpfile();
        assert(f != NULL && read_pair(f,&v) == FINISHED);
        assert(fclose(f) == 0);
    }
    /* 14. Storage lifetime and ownership */
    {
        assert(new_run(0) == NULL);
        unsigned *p = new_run(4);
        assert(p != NULL);
        for (size_t i = 0; i < 4; ++i) assert(p[i] == 0u);
        free(p);
    }
    /* 15. Passing behaviour as data */
    {
        unsigned data[] = {0,1,5};
        transform(data,3,triple);
        assert(data[0] == 0 && data[1] == 3 && data[2] == 15);
    }
    /* 16. Recursion and a search boundary */
    {
        unsigned run[] = {0,0,9,0};
        assert(quiet(run,4) == 2 && quiet(run,2) == 2);
        assert(quiet(NULL,0) == 0);
    }
    /* 17. Quantization before floating point */
    {
        assert(in_metres_per_second(13) == 1.625);
        assert(round_speed(11) == 1 && round_speed(12) == 2);
        for (unsigned t = 0; t < 32768u; ++t) {
            unsigned back = 8u*round_speed(t);
            assert(back <= t + 4u && t <= back + 3u);
        }
    }
    /* 18. One second of motion */
    {
        assert(doubled_step(0,1) + doubled_step(1,0) == 2);
        assert(doubled_step(0,1)/2 + doubled_step(1,0)/2 == 0);
    }
    /* 19. From a pair to a whole trajectory */
    {
        unsigned v[] = {4, 3, 2};
        assert(doubled_path(v,1) == 0);
        assert(doubled_path(v,3) == 12);
        unsigned high[8] = {4096,4096,4096,4096,4096,4096,4096,4096};
        assert(doubled_path(high,8) == 57344);
    }
    /* 20. A distance report with an error budget */
    {
        unsigned t[] = {0, 16, 32, 48}, answer = 77;
        assert(report(t,4,&answer) && answer == 18);
        unsigned ties[] = {4,4};
        assert(report(ties,2,&answer) && answer == 2);
        unsigned bad[] = {0,32768};
        assert(!report(bad,2,&answer) && answer == 2);
        assert(!report(NULL,0,&answer) && answer == 2);
        assert(!report(NULL,9,&answer) && answer == 2);
    }
    puts("Measurement checks passed.");
    return 0;
}
