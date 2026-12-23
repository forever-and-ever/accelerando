// All 2^8 ways of splitting store pairs in the same two-row lap.
#include "counters.h"
#include "prep.h"

#ifdef PREP_CUT
enum { arms = 42, offsets = 2, rounds = 7, calls = 131072 };
#elif defined(PREP_CROSS)
// Table index 2*k or 2*k+1: physical slot, both at byte 4*k mod 64.
enum { arms = 32, offsets = 2, rounds = 7, calls = 131072 };
#else
enum { arms = 256, offsets = 2, rounds = 7, calls = 32768 };
#endif
extern prep_fn *const variants[arms];
static byte plane[2][8192] __attribute__((aligned(4096)));
static int16_t canvas[4096 + 128] __attribute__((aligned(4096)));
static int16_t *const tmp = canvas + 64;

static void fill(unsigned delta) {
    // Three base-eight digits, four base-six digits. No raw byte, zero
    // or previous output byte supplies any byte of the next answer.
    for (unsigned i = 0; i < 4096; ++i) {
        unsigned a = i >> 3, b = a;
        for (unsigned k = 0; k < (i & 7); ++k) {
            if (k < 2)
                a /= 8;
            b /= 6;
        }
        plane[0][i] = 17 + a % 8;
        plane[1][i + delta] = 42 + b % 6;
    }
}

static void check(const byte *src, unsigned arm) {
#ifdef PREP_CUT
    if (arm >= 5 && arm < 25) {
        for (unsigned i = 0; i < 8192; ++i)
            if (((const byte *)tmp)[i] != src[i % 32])
                quit(13);
    } else
#else
    (void)arm;
#endif
    {
        for (unsigned i = 0; i < 4096; ++i)
            if (tmp[i] != 16 * src[i])
                quit(11);
    }
    for (unsigned i = 0; i < 64; ++i)
        if (canvas[i] != -1 || tmp[4096 + i] != -1)
            quit(12);
}

__attribute__((noinline))
static void series(prep_fn *fn, const byte *other, unsigned n) {
    for (unsigned i = 0; i < n; ++i)
        fn(tmp, (i & 1) ? other : plane[0], 64, 64, 64, 0, 0);
}

struct reading {
    unsigned arm, offset;
    u64 ns, cycles, instructions, enabled, running;
};

static struct reading samples[rounds][arms * offsets];

static void sweep(void) {
    long leader = event(0, -1);
    long member = event(1, leader);
    unsigned seed = 0x11973b;
    for (unsigned r = 0; r < rounds; ++r) {
        unsigned order[arms * offsets];
        for (unsigned i = 0; i < arms * offsets; ++i) {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            unsigned j = seed % (i + 1);
            if (i != j)
                order[i] = order[j];
            order[j] = i;
        }
        for (unsigned i = 0; i < arms * offsets; ++i) {
            unsigned arm = order[i] % arms, delta = (order[i] / arms) * 1024;
            prep_fn *fn = variants[arm];
            const byte *other = plane[1] + delta;
            fill(delta);
            fn(tmp, plane[0], 64, 64, 64, 0, 0);
            check(plane[0], arm);
            fn(tmp, other, 64, 64, 64, 0, 0);
            check(other, arm);
            series(fn, other, calls / 2);
            struct counts a = read_group(leader);
            u64 start = now();
            series(fn, other, calls);
            u64 ns = now() - start;
            struct counts b = read_group(leader);
            samples[r][i] = (struct reading){
                arm, delta, ns, b.cycles - a.cycles, b.insns - a.insns,
                b.enabled - a.enabled, b.running - a.running};
            check(other, arm);
        }
    }
    if (invoke(57, member, 0, 0, 0, 0) || invoke(57, leader, 0, 0, 0, 0))
        quit(15);
}

asm(".text\n.global _start\n_start:\n b begin");
_Noreturn void begin(void) {
    singleton();
    for (unsigned i = 0; i < sizeof canvas / sizeof *canvas; ++i)
        canvas[i] = -1;
    sweep();
    singleton();
    print("pitch\toffset\tround\tname\tcalls\tns\tcycles\tinstructions\tenabled\trunning\n");
    for (unsigned r = 0; r < rounds; ++r)
        for (unsigned i = 0; i < arms * offsets; ++i) {
            const struct reading *s = &samples[r][i];
            field(64, '\t');
            field(s->offset, '\t');
            field(r, '\t');
            field(s->arm, '\t');
            field(calls, '\t');
            field(s->ns, '\t');
            field(s->cycles, '\t');
            field(s->instructions, '\t');
            field(s->enabled, '\t');
            field(s->running, '\n');
        }
    quit(0);
}
