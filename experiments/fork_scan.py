"""Exhaustive small-frame checks for the mixed checker laws and Gödel traces."""

from itertools import product

from heyting_parallax import HFrame, sawtooth_frame


def fork(mask: tuple[bool, ...]) -> HFrame:
    heights = {"z": 0}
    refinements = set()
    for i, free in enumerate(mask, start=1):
        heights[f"m{i}"] = heights[f"r{i}"] = i
        refinements.add((f"r{i}", "z" if free or i == 1 else f"m{i - 1}"))
    worlds = list(heights)
    le = refinements | {(w, w) for w in worlds}
    acc = {(w, u) for w in worlds for u in worlds if heights[w] > heights[u]}
    return HFrame(worlds, le, acc)


def check(frame: HFrame, mask: tuple[bool, ...]) -> tuple[int, int]:
    worlds = frame.worlds
    assert frame.has_exact_ruler_lock()
    truth = frozenset(worlds)
    i_succ = {w: set(frame.acc_i(w)) for w in worlds}
    c_succ = {w: set(frame.acc_c(w)) for w in worlds}
    up = {w: set(frame.up(w)) for w in worlds}

    def box(c, p):
        succ = c_succ if c else i_succ
        return frozenset(w for w in worlds if succ[w] <= p)

    def imp(p, q):
        return frozenset(w for w in worlds if up[w].isdisjoint(p - q))

    def neg(p):
        return imp(p, set())

    images = set()
    for bits in product((False, True), repeat=len(worlds)):
        p = frozenset(w for w, b in zip(worlds, bits) if b)
        ip, cp = box(False, p), box(True, p)
        images.update((ip, cp))
        assert box(False, ip | neg(ip)) == box(False, ip)
        assert box(False, neg(neg(ip))) <= box(False, ip)
        assert box(False, imp(cp, ip)) == box(True, imp(cp, ip))
    for a in images:
        assert box(False, a) == box(True, a)
        for b in images:
            assert box(False, imp(a, b)) == box(True, imp(a, b))

    def stack(word, p):
        for c in word:
            p = box(c, p)
        return p

    k = neg(box(True, set()))
    i_bot = box(False, set())
    lem = i_bot | neg(i_bot)
    rung = i_bot
    for free in mask[:-1]:
        assert (box(False, rung | neg(i_bot)) == box(False, rung)) == free
        rung = box(False, rung)
    words = [w for n in range(len(mask)) for w in product((False, True), repeat=n)]
    probes = {w: (stack(w, k), stack(w, lem)) for w in words}
    for u, v in product(words, repeat=2):
        fits = (not u and not v) or (
            bool(u and v) and len(u) <= len(v) and u[0] <= v[0]
        )
        assert all(imp(a, b) == truth for a, b in zip(probes[u], probes[v])) == fits

    g = frame.eval_imsys(1, [(0, 0, True, False, False)], [False])
    assert {w for w in worlds if g[w][0]} == k
    paths = product(*[(f"m{i}", f"r{i}") for i in range(1, len(mask) + 1)])
    traces = {tuple(g[w][0] for w in path) for path in paths}
    expected = product(*[(False, True) if free else (True,) for free in mask])
    assert traces == set(expected)
    return 2 ** len(worlds), len(words) ** 2


def main() -> None:
    old = sawtooth_frame(2)
    empty = {w: False for w in old.worlds}
    ib = {w: old.holds_box_i(empty, w) for w in old.worlds}
    lem = {w: ib[w] or old.holds_neg(ib, w) for w in old.worlds}
    assert old.holds_box_i(lem, "r2") and not old.holds_box_i(ib, "r2")
    print("[OK] sawtooth r2 separates ruler lock from boxed excluded middle")
    frames = predicates = comparisons = laws = 0
    for n in range(6):
        for tail in product((False, True), repeat=max(0, n - 1)):
            mask = (True,) + tail if n else ()
            p, c = check(fork(mask), mask)
            frames += 1
            predicates += p
            comparisons += c
            laws += max(0, n - 1)
    print(
        f"[OK] {frames} forks, {predicates} predicates, {comparisons} word pairs, {laws} crossed laws"
    )


if __name__ == "__main__":
    main()
