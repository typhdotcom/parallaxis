#!/usr/bin/env python3
"""Explore 2D Heyting-GL (iGL) frames with bimodal (Box_i, Box_c) clocks.

Verifies:
1. Exact Ruler Lock (Box_c^n bot <-> Box_i^n bot for all worlds and all n)
   on both `parallaxFrame5` and `sawtoothFrame(N)`.
2. Purely constructive hole (~~Box_i bot -> Box_i bot) and ruler-locked
   bimodal iMSys ignition on `parallaxFrame5`.
3. Unbounded flips of the single-vertex Gödel sentence `x0 <-> ~Box_i(x0)`
   on the ruler-locked `sawtoothFrame(N)`, shattering the classical 2-flip
   Interval Law via acc-drop along <=.
"""

from __future__ import annotations


class HFrame:
    """Finite Heyting-GL frame (W, le, acc) where acc(w, u) means w sees u."""

    def __init__(
        self, worlds: list[str], le: set[tuple[str, str]], acc: set[tuple[str, str]]
    ):
        self.worlds = worlds
        self.le = set(le)
        self.acc = set(acc)
        self._verify()

    def _verify(self) -> None:
        W = self.worlds
        for w in W:
            assert (w, w) in self.le, f"le not reflexive at {w}"
            assert (w, w) not in self.acc, f"acc not irreflexive at {w}"
        for x in W:
            for y in W:
                if (x, y) in self.le and (y, x) in self.le:
                    assert x == y, f"le not antisymmetric: {x}, {y}"
                for z in W:
                    if (x, y) in self.le and (y, z) in self.le:
                        assert (x, z) in self.le, f"le not transitive: {x},{y},{z}"
                    if (x, y) in self.acc and (y, z) in self.acc:
                        assert (x, z) in self.acc, f"acc not transitive: {x},{y},{z}"
                    if (x, y) in self.le and (y, z) in self.acc:
                        assert (x, z) in self.acc, f"le_acc failed: {x} <= {y} acc {z}"
                    if (x, y) in self.acc and (y, z) in self.le:
                        assert (x, z) in self.acc, f"acc_le failed: {x} acc {y} <= {z}"

    def is_max(self, w: str) -> bool:
        return all(u == w for u in self.worlds if (w, u) in self.le)

    def acc_i(self, w: str) -> list[str]:
        return [u for u in self.worlds if (w, u) in self.acc]

    def acc_c(self, w: str) -> list[str]:
        return [u for u in self.worlds if (w, u) in self.acc and self.is_max(u)]

    def up(self, w: str) -> list[str]:
        return [u for u in self.worlds if (w, u) in self.le]

    def rank_i(self) -> dict[str, int]:
        memo: dict[str, int] = {}

        def go(w: str) -> int:
            if w not in memo:
                succs = self.acc_i(w)
                memo[w] = 0 if not succs else 1 + max(go(u) for u in succs)
            return memo[w]

        for w in self.worlds:
            go(w)
        return memo

    def rank_c(self) -> dict[str, int]:
        memo: dict[str, int] = {}

        def go(w: str) -> int:
            if w not in memo:
                succs = self.acc_c(w)
                memo[w] = 0 if not succs else 1 + max(go(u) for u in succs)
            return memo[w]

        for w in self.worlds:
            go(w)
        return memo

    def has_exact_ruler_lock(self) -> bool:
        return self.rank_i() == self.rank_c()

    def holds_neg(self, val: dict[str, bool], w: str) -> bool:
        return all(not val[u] for u in self.up(w))

    def holds_imp(self, a: dict[str, bool], b: dict[str, bool], w: str) -> bool:
        return all((not a[u]) or b[u] for u in self.up(w))

    def holds_box_i(self, a: dict[str, bool], w: str) -> bool:
        return all(a[u] for u in self.acc_i(w))

    def holds_box_c(self, a: dict[str, bool], w: str) -> bool:
        return all(a[u] for u in self.acc_c(w))

    def eval_imsys(
        self,
        nv: int,
        edges: list[tuple[int, int, bool, bool, bool]],
        nu: list[bool],
    ) -> dict[str, list[bool]]:
        """Evaluate conjunctive bimodal iMSys:
        x_v <-> neg^{nu[v]} ( /\\_{src=v} neg^{a} Box_{clk}(neg^{b} x_{tgt}) )
        where clk=False is Box_i and clk=True is Box_c.
        """
        ranks = self.rank_i()
        by_rank: dict[int, list[str]] = {}
        for w, r in ranks.items():
            by_rank.setdefault(r, []).append(w)

        val: dict[str, list[bool]] = {}
        max_r = max(ranks.values(), default=0)
        for r in range(max_r + 1):
            # Compute all boxed atoms at every world of rank <= r using val at rank < r.
            worlds_le_r = [w for w, rw in ranks.items() if rw <= r]
            box_val: list[dict[str, bool]] = []
            for _src, tgt, _a, b, clk in edges:
                bv: dict[str, bool] = {}
                for w in worlds_le_r:
                    succs = self.acc_c(w) if clk else self.acc_i(w)
                    ok = True
                    for u in succs:
                        lit_u = (
                            all(not val[u2][tgt] for u2 in self.up(u))
                            if b
                            else val[u][tgt]
                        )
                        if not lit_u:
                            ok = False
                            break
                    bv[w] = ok
                box_val.append(bv)

            # Evaluate each vertex at worlds of rank r using Heyting negations on <=-cones.
            for w in by_rank.get(r, []):
                row: list[bool] = []
                for v in range(nv):
                    out_idx = [idx for idx, e in enumerate(edges) if e[0] == v]

                    def conj_at(u: str) -> bool:
                        for idx in out_idx:
                            a = edges[idx][2]
                            bv = box_val[idx]
                            lit = all(not bv[u2] for u2 in self.up(u)) if a else bv[u]
                            if not lit:
                                return False
                        return True

                    if nu[v]:
                        res = all(not conj_at(u) for u in self.up(w))
                    else:
                        res = conj_at(w)
                    row.append(res)
                val[w] = row

        # Sanity check persistence
        for w in self.worlds:
            for u in self.up(w):
                for v in range(nv):
                    assert (not val[w][v]) or val[u][v], (
                        f"persistence failed at {w} <= {u}, v={v}"
                    )
        return val


def parallax_frame_5() -> HFrame:
    """5-world ruler-locked Heyting-GL frame: t, r <= a, b, c."""
    W = ["t", "r", "a", "b", "c"]
    le = {(w, w) for w in W} | {("r", "a")}
    acc = {
        ("t", "r"),
        ("t", "a"),
        ("t", "b"),
        ("t", "c"),
        ("r", "c"),
        ("b", "c"),
    }
    return HFrame(W, le, acc)


def sawtooth_frame(n: int) -> HFrame:
    """Ruler-locked sawtooth frame of chain length n + 1 (levels 0..n)."""
    W: list[str] = []
    le: set[tuple[str, str]] = set()
    acc: set[tuple[str, str]] = set()
    level: dict[str, int] = {}

    for k in range(n + 1):
        rk = f"r{k}"
        W.append(rk)
        level[rk] = k
        if k >= 2 and k % 2 == 0:
            ak = f"a{k}"
            bk = f"b{k}"
            W.extend([ak, bk])
            level[ak] = k
            level[bk] = k
            le.add((rk, ak))

    for w in W:
        le.add((w, w))
    for w in W:
        if w.startswith("a"):
            continue
        for u in W:
            if level[u] < level[w]:
                acc.add((w, u))
    return HFrame(W, le, acc)


def main() -> None:
    F5 = parallax_frame_5()
    assert F5.has_exact_ruler_lock(), "parallax_frame_5 must have exact ruler lock"

    # 1. Purely constructive hole: ~~Box_i bot -> Box_i bot
    box_i_bot = {w: len(F5.acc_i(w)) == 0 for w in F5.worlds}
    n_box_i_bot = {w: F5.holds_neg(box_i_bot, w) for w in F5.worlds}
    nn_box_i_bot = {w: F5.holds_neg(n_box_i_bot, w) for w in F5.worlds}
    dne_box_i_bot = {w: F5.holds_imp(nn_box_i_bot, box_i_bot, w) for w in F5.worlds}
    assert not dne_box_i_bot["r"]
    assert F5.holds_box_c(dne_box_i_bot, "t")
    assert not F5.holds_box_i(dne_box_i_bot, "t")
    print(
        "[OK] parallaxFrame5: exact ruler lock + purely constructive hole ~~Box_i bot -> Box_i bot"
    )

    # 2. Ruler-locked bimodal self-referential HSys ignition on parallaxFrame5:
    #    x0 <-> Box_0(~x0) \/ ~Box_0(~x0)
    #    x1 <-> Box_1(x0) -> Box_0(x0)
    #    Compare synchronized (Box_0 = Box_1 = Box_c) vs bimodal (Box_0 = Box_i, Box_1 = Box_c).
    def eval_ignition_hsys(
        F: HFrame, box0_classical: bool, box1_classical: bool
    ) -> dict[str, tuple[bool, bool]]:
        ranks = F.rank_i()
        val0: dict[str, bool] = {}
        val1: dict[str, bool] = {}
        max_r = max(ranks.values(), default=0)
        for r in range(max_r + 1):
            worlds_le = [w for w, rw in ranks.items() if rw <= r]
            # Evaluate Box_0(~x0), Box_0(x0), Box_1(x0) at all worlds of rank <= r
            b0_nx0: dict[str, bool] = {}
            b0_x0: dict[str, bool] = {}
            b1_x0: dict[str, bool] = {}
            for w in worlds_le:
                s0 = F.acc_c(w) if box0_classical else F.acc_i(w)
                s1 = F.acc_c(w) if box1_classical else F.acc_i(w)
                b0_nx0[w] = all(all(not val0[u2] for u2 in F.up(u)) for u in s0)
                b0_x0[w] = all(val0[u] for u in s0)
                b1_x0[w] = all(val0[u] for u in s1)
            for w in [w for w, rw in ranks.items() if rw == r]:
                # x0 <-> Box_0(~x0) \/ ~Box_0(~x0)
                val0[w] = b0_nx0[w] or all(not b0_nx0[u] for u in F.up(w))
                # x1 <-> Box_1(x0) -> Box_0(x0)
                val1[w] = all((not b1_x0[u]) or b0_x0[u] for u in F.up(w))
        for w in F.worlds:
            for u in F.up(w):
                assert (not val0[w]) or val0[u]
                assert (not val1[w]) or val1[u]
        return {w: (val0[w], val1[w]) for w in F.worlds}

    v_sync = eval_ignition_hsys(F5, box0_classical=True, box1_classical=True)
    v_bi = eval_ignition_hsys(F5, box0_classical=False, box1_classical=True)
    # Synchronized: x1 is true at every world (provable under both Box_c and Box_i at t)
    assert all(v_sync[w][1] for w in F5.worlds)
    # Desynchronized (ruler-locked!): x0 is a purely constructive hole at t, and x1(t) flips True -> False!
    assert v_bi["t"][0] is True
    assert all(v_bi[u][0] for u in F5.acc_c("t"))  # t |= Box_c(x0)
    assert not all(v_bi[u][0] for u in F5.acc_i("t"))  # t |/= Box_i(x0)
    assert v_bi["t"][1] is False  # x1(t) flipped from True to False!
    print(
        "[OK] parallaxFrame5 HSys: sync x1=True everywhere; ruler-locked bimodal flips x1(t) True->False and x0 is a purely constructive hole"
    )

    # 3. Check Sawtooth Frame for N = 6: Gödel sentence x0 <-> ~Box_i(x0) flips 6 times!
    for N in (4, 6, 8):
        FN = sawtooth_frame(N)
        assert FN.has_exact_ruler_lock(), f"sawtooth({N}) must have exact ruler lock"
        val = FN.eval_imsys(1, [(0, 0, True, False, False)], [False])
        chain = [val[f"r{k}"][0] for k in range(N + 1)]
        expected = [(k % 2 == 1) for k in range(N + 1)]
        assert chain == expected, f"Expected {expected}, got {chain}"
        flips = sum(1 for k in range(N) if chain[k] != chain[k + 1])
        assert flips == N
        print(
            f"[OK] sawtoothFrame({N}): exact ruler lock, Gödel sentence flips {flips} times: {chain}"
        )


if __name__ == "__main__":
    main()
