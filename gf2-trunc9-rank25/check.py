"""Check a rank-25 GF(2) scheme for the truncated product mod x^9.

The 25 rank-one terms (u, v, w bitmasks, hex) are below. The check expands
them over GF(2) and compares with the target tensor {(i, j, i+j) : i+j < 9}.
Expected output:
    N 9 rank 25 valid True symdiff 0
    control rank 24 valid False symdiff 36
The control drops one term; it must fail, so the script exits 1 if it passes.
Run: python3 -I check.py
"""
N = 9
TERMS = [
    (0x1, 0x1, 0x1fd),
    (0x4, 0x4, 0x74),
    (0x7, 0x7, 0x24),
    (0x8, 0x8, 0x108),
    (0x9, 0x9, 0x1c8),
    (0x11, 0x11, 0xf0),
    (0x12, 0x12, 0x70),
    (0x1c, 0x1c, 0x50),
    (0x1e, 0x1e, 0x1d0),
    (0x31, 0x31, 0x120),
    (0x34, 0x34, 0x20),
    (0x39, 0x39, 0x1e0),
    (0x3d, 0x3d, 0xe0),
    (0x58, 0x58, 0x13c),
    (0x5a, 0x5a, 0x7c),
    (0x5d, 0x5d, 0x1fc),
    (0x5f, 0x5f, 0xbc),
    (0x70, 0x70, 0x40),
    (0x76, 0x76, 0x40),
    (0x9c, 0x9c, 0x11a),
    (0x9d, 0x9d, 0x1a),
    (0x9e, 0x9e, 0x19a),
    (0x9f, 0x9f, 0x9a),
    (0x15c, 0x15c, 0x100),
    (0x15d, 0x15d, 0x100),
]

def scheme_ok(terms, N):
    acc = set()
    for u, v, w in terms:
        for i in range(N):
            if not (u >> i) & 1:
                continue
            for j in range(N):
                if not (v >> j) & 1:
                    continue
                for k in range(N):
                    if (w >> k) & 1:
                        acc ^= {(i, j, k)}
    target = {(i, j, i + j) for i in range(N) for j in range(N) if i + j < N}
    return acc == target, len(acc ^ target)

ok, diff = scheme_ok(TERMS, N)
print("N", N, "rank", len(TERMS), "valid", ok, "symdiff", diff)
assert ok and diff == 0

control = TERMS[:-1]
cok, cdiff = scheme_ok(control, N)
print("control rank", len(control), "valid", cok, "symdiff", cdiff)
assert not cok, "control must fail"
