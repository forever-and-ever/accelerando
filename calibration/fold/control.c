typedef unsigned long word;

#define BODY(name, n, op)                                                      \
    __attribute__((aligned(64))) word name##n(const word *p) {                 \
        word v = 0;                                                            \
        for (unsigned i = 0; i < n; ++i)                                       \
            v op p[i];                                                         \
        return v;                                                              \
    }

#define FOLDS(n)                                                               \
    BODY(sum, n, +=)                                                           \
    BODY(xor, n, ^=)

FOLDS(8)
FOLDS(12)
FOLDS(16)
