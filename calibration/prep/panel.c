// Freestanding Linux/AArch64. Compare the dispatched 8-bit mct callbacks
// with the same seven-argument call loop, including its setup and return.
#include "counters.h"
#include "prep.h"

extern prep_fn dav1d_prep_8tap_regular_8bpc_neon_i8mm;
extern prep_fn dav1d_prep_bilin_8bpc_neon;
extern prep_fn group1, group4, group8;

static void compiler(int16_t *restrict tmp, const byte *restrict src,
                     ptrdiff_t stride, int w, int h, int mx, int my) {
    (void)w;
    (void)h;
    (void)mx;
    (void)my;
    for (int y = 0; y < 64; y++)
        for (int x = 0; x < 64; x++)
            tmp[y * 64 + x] = src[y * stride + x] * 16;
}

static void selected(int16_t *tmp, const byte *src, ptrdiff_t stride,
                     int w, int h, int mx, int my) {
    prep_select(dav1d_prep_8tap_regular_8bpc_neon_i8mm, tmp, stride, w, h, mx, my)(
        tmp, src, stride, w, h, mx, my);
}

struct trial {
    const char *name;
    prep_fn *fn;
};
static const struct trial panel[] = {
    {"regular", dav1d_prep_8tap_regular_8bpc_neon_i8mm},
    {"bilin", dav1d_prep_bilin_8bpc_neon},
    {"clang", compiler},
    {"prep", accelerando_prep64},
    {"guard", selected},
    {"group1", group1},
    {"group4", group4},
    {"group8", group8},
};

static const struct layout {
    unsigned pitch, offset;
} layouts[] = {{64, 0}, {128, 0}, {1920, 0}, {1920, 13}, {3840, 0}};
enum {
    count = sizeof panel / sizeof *panel,
    shapes = sizeof layouts / sizeof *layouts,
    rounds = 6,
    calls = 131072
};

static byte planes[2][4096 * 65] __attribute__((aligned(4096)));
static int16_t canvas[4096 + 128] __attribute__((aligned(4096)));
static int16_t *const tmp = canvas + 64;

static unsigned draw(unsigned *state) {
    unsigned x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return *state = x;
}

static void prepare(unsigned pitch, unsigned offset, unsigned seed) {
    for (unsigned i = 0; i < 4096; ++i) {
        unsigned k = offset + i / 64 * pitch + i % 64;
        byte a = draw(&seed) >> 24, b = draw(&seed) >> 24;
        if (i % 8 == 0) {
            while (!(a & 15))
                a = draw(&seed) >> 24;
            while (!(b & 15) || ((a ^ b) & 15) == 0)
                b = draw(&seed) >> 24;
        }
        planes[0][k] = a;
        planes[1][k] = b;
    }
}

static void check(const byte *src, unsigned pitch) {
    for (unsigned i = 0; i < 4096; i++)
        if (tmp[i] != src[i / 64 * pitch + i % 64] * 16)
            quit(11);
    for (unsigned i = 0; i < 64; ++i)
        if (canvas[i] != -1 || tmp[4096 + i] != -1)
            quit(12);
}

// End each 64-byte row at a read-only page boundary, then start it
// immediately after a guard. No neighbouring row can supply a stray byte.
static void edges(void) {
    enum { step = 8192, size = 65 * step };
    static byte guarded[size] __attribute__((aligned(4096)));
    for (unsigned y = 0; y <= 64; ++y)
        if (invoke(226, (long)(guarded + y * step), 4096, 0, 0, 0))
            quit(13);
    for (unsigned side = 0; side < 2; ++side) {
        byte *p = guarded + (side ? step - 64 : 4096);
        for (unsigned y = 0; y < 64; ++y)
            for (unsigned x = 0; x < 64; ++x)
                p[y * step + x] = (y * 64 + x + side) & 255;
    }
    for (unsigned y = 0; y < 64; ++y)
        if (invoke(226, (long)(guarded + y * step + 4096), 4096, 1, 0, 0))
            quit(14);
    for (unsigned j = 0; j < count; ++j) {
        for (unsigned side = 0; side < 2; ++side) {
            const byte *p = guarded + (side ? step - 64 : 4096);
            for (unsigned i = 0; i < 4096; ++i)
                tmp[i] = -1;
            panel[j].fn(tmp, p, step, 64, 64, 0, 0);
            check(p, step);
        }
    }
}

__attribute__((noinline))
static void series(prep_fn *fn, unsigned pitch, unsigned offset, unsigned n) {
    for (unsigned i = 0; i < n; ++i)
        fn(tmp, planes[i & 1] + offset, pitch, 64, 64, 0, 0);
}

struct reading {
    unsigned id;
    u64 ns, cycles, instructions, enabled, running;
};
static struct reading samples[shapes][rounds][count];

static void probe(void) {
    long leader = event(0, -1);
    long member = event(1, leader);
    unsigned state = 0x5ca772;
    for (unsigned l = 0; l < shapes; l++) {
        unsigned pitch = layouts[l].pitch, offset = layouts[l].offset;
        for (unsigned r = 0; r < rounds; ++r) {
            unsigned order[count];
            for (unsigned j = 0; j < count; ++j) {
                unsigned i = draw(&state) % (j + 1);
                if (i < j)
                    order[j] = order[i];
                order[i] = j;
            }
            prepare(pitch, offset, draw(&state));
            for (unsigned j = 0; j < count; ++j) {
                prep_fn *fn = panel[order[j]].fn;
                for (unsigned a = 0; a < 2; ++a) {
                    const byte *p = planes[a] + offset;
                    fn(tmp, p, pitch, 64, 64, 0, 0);
                    check(p, pitch);
                }
                series(fn, pitch, offset, calls * 5 / 8);
                struct counts a = read_group(leader);
                u64 start = now();
                series(fn, pitch, offset, calls);
                u64 ns = now() - start;
                struct counts b = read_group(leader);
                samples[l][r][j] = (struct reading){
                    order[j], ns, b.cycles - a.cycles, b.insns - a.insns,
                    b.enabled - a.enabled, b.running - a.running};
                check(planes[1] + offset, pitch);
            }
        }
    }
    if (invoke(57, member, 0, 0, 0, 0) || invoke(57, leader, 0, 0, 0, 0))
        quit(15);
}

asm(".text\n.global _start\n_start:\n b begin");
_Noreturn void begin(void) {
    singleton();
    for (unsigned i = 0; i < sizeof canvas / sizeof *canvas; i++)
        canvas[i] = -1;
    edges();
    probe();
    singleton();
    print("pitch\toffset\tround\tname\tcalls\tns\tcycles\tinstructions\tenabled\trunning\n");
    for (unsigned l = 0; l < shapes; ++l)
        for (unsigned r = 0; r < rounds; ++r)
            for (unsigned j = 0; j < count; ++j) {
                const struct reading *p = &samples[l][r][j];
                field(layouts[l].pitch, '\t');
                field(layouts[l].offset, '\t');
                field(r, '\t');
                print(panel[p->id].name);
                print("\t");
                field(calls, '\t');
                field(p->ns, '\t');
                field(p->cycles, '\t');
                field(p->instructions, '\t');
                field(p->enabled, '\t');
                field(p->running, '\n');
            }
    quit(0);
}
