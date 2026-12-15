# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Cross-check periodic repair against the bimodal evaluator and irregular clocks."""

from itertools import product
from random import Random

from two_clock import eval_bimodal


def rotate(xs, k=1):
    return xs[k:] + xs[:k]


def period(xs):
    return next(k for k in range(1, len(xs) + 1) if rotate(xs, k) == xs)


def step(dead, twists, visible):
    return tuple(
        x or (v and (t ^ y)) for x, t, v, y in zip(dead, twists, visible, rotate(dead))
    )


def run(twists, delay, rng=None):
    """Tick at the first allowed time, optionally skip later, then tick forever."""
    n = len(twists)
    dead = (0,) * n
    times = [0] * n
    full = max(delay) + (n if rng else 0)
    for level in range(full + n + 1):
        visible = [
            level >= d
            and (rng is None or level == d or level >= full or rng.randrange(3) == 0)
            for d in delay
        ]
        updated = step(dead, twists, visible)
        if updated == dead and level >= full:
            return dead, times
        for i, (x, y) in enumerate(zip(dead, updated)):
            if x != y:
                times[i] = level + 1
        dead = updated
    raise AssertionError("cycle did not stabilize within one fully visible lap")


def check_evaluator(twists, delay, dead, times, rng):
    """Choose independent vertex and outer signs. Solve for the inner signs."""
    n = len(twists)
    nu = [rng.randrange(2) for _ in twists]
    a = [rng.randrange(2) for _ in twists]
    initial = tuple(u ^ s ^ 1 for u, s in zip(nu, a))
    edges = []
    for i, t in enumerate(twists):
        j = (i + 1) % n
        b = initial[j] ^ t ^ 1
        edges.append((i, j, a[i], b, int(delay[i] > 0)))
    budget = max(delay)
    levels = budget + n + 4
    result = eval_bimodal(
        n, edges, nu, [True] * levels, [i >= budget for i in range(levels)], levels
    )
    final = tuple(x ^ d for x, d in zip(initial, dead))
    assert result["lim"] == final
    assert result["prov0"] == tuple(x and y for x, y in zip(initial, final))
    assert result["stab"] == max(times)
    for level, row in enumerate(result["vals"]):
        assert row == tuple(x ^ (0 < h <= level) for x, h in zip(initial, times))
    return sum(final[i] != (nu[i] ^ a[i] ^ b ^ final[j]) for i, j, _, b, _ in edges)


def analyze(twists, rng):
    n = len(twists)
    positions = [i for i, t in enumerate(twists) if t]
    weight = len(positions)
    if not weight:
        zeros = (0,) * n
        assert check_evaluator(twists, zeros, zeros, zeros, rng) == 0
        return {zeros: (0, 0, 1)}
    distance = [1 + min((j - i) % n for j in positions) for i in range(n)]
    gaps = [distance[(i + 1) % n] for i in positions]
    outcomes = {}
    for keep in product(range(2), repeat=weight):
        if any(x and y for x, y in zip(keep, rotate(keep))):
            continue
        selected = {i for i, bit in zip(positions, keep) if bit}
        budget = max(g * b for g, b in zip(gaps, keep))
        delay = tuple(budget if i in selected else 0 for i in range(n))
        dead, times = run(twists, delay)
        assert dead == tuple(
            (i + d - 1) % n not in selected for i, d in enumerate(distance)
        )
        assert times == [x * d for x, d in zip(dead, distance)]
        failures = check_evaluator(twists, delay, dead, times, rng)
        assert failures == weight - 2 * len(selected)
        assert dead not in outcomes
        outcomes[dead] = budget, failures, period(tuple(zip(twists, delay)))
    if weight % 2 == 0:
        assert sorted(d for d, f, _ in outcomes.values() if f == 0) == sorted(
            [max(gaps[::2]), max(gaps[1::2])]
        )
    for k in range(period(twists), n + 1, period(twists)):
        if n % k == 0:
            assert min(f for _, f, p in outcomes.values() if k % p == 0) == (n // k) * (
                sum(twists[:k]) % 2
            )
    return outcomes


def main():
    rng = Random(902100)
    patterns = canonical = exhaustive = irregular = 0
    examples = {(1, 0, 1, 0, 0, 0, 0, 0), (1,) * 6, (1,) * 9, (1, 0) * 5}
    for n in range(1, 11):
        odd_periods = []
        for twists in product(range(2), repeat=n):
            outcomes = analyze(twists, rng)
            patterns += 1
            canonical += len(outcomes)
            if sum(twists) % 2:
                odd_periods.extend(p for _, _, p in outcomes.values())
                assert all(p * f >= n for _, f, p in outcomes.values())
            if n <= 5:
                observed = {}
                for delay in product(range(n + 1), repeat=n):
                    dead, _ = run(twists, delay)
                    observed[dead] = min(observed.get(dead, n + 1), max(delay))
                    exhaustive += 1
                assert observed == {z: v[0] for z, v in outcomes.items()}
            for _ in range(8):
                delay = tuple(rng.randrange(n + 1) for _ in range(n))
                dead, _ = run(twists, delay, rng)
                assert outcomes[dead][0] <= max(delay)
                irregular += 1
            if twists in examples:
                best = {
                    k: min(f for _, f, p in outcomes.values() if k % p == 0)
                    for k in range(1, n + 1)
                    if n % k == 0 and k % period(twists) == 0
                }
                prices = sorted(d for d, f, _ in outcomes.values() if f == 0)
                print(
                    "".join(map(str, twists)),
                    "period minima",
                    best,
                    "perfect budgets",
                    prices,
                )
        assert min(odd_periods) == (n & -n)
    print(
        f"[OK] {patterns} words, {canonical} bimodal realizations, "
        f"{exhaustive} suffix assignments, {irregular} irregular fair schedules"
    )


if __name__ == "__main__":
    main()
