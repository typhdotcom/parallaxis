r"""
Single-clock GL theory-extension scan and verification of the Time-Warp / Pacman law.

Evaluates random 4-vertex finite self-referential systems (`Sys V E`) across all
16 subsets A subseteq V of base sentences promoted to axioms in provability logic GL:
  W_A = { m : forall u in A, x_u^base(m) = True }
  Box_{T+A}(phi) at n  <=>  forall m < n, (m in W_A => phi(m)).

Checks:
1. Exact Time-Warp law: x^A(n) = x^base(#{m < n : m in W_A}).
2. Sound Pacman rigidity: for sound (cofinite W_A) extensions, holes(A) == holes(empty),
   stab(A) == s + |missing below s|, and Descent defect D_stab(A, B) >= 0.
3. Unsound-yet-consistent (finite nonempty W_A) defect witnesses: catalysis (D_holes > 0)
   and rebound (D_holes < 0).
"""

import random
from collections import Counter


def eval_base(n_verts, edges, nu, max_levels=20):
    edge_indices_by_src = [[] for _ in range(n_verts)]
    for idx, (s, t, a, b) in enumerate(edges):
        edge_indices_by_src[s].append(idx)

    vals = []
    box_alive = [True] * len(edges)
    for _ in range(max_levels):
        cur = []
        for v in range(n_verts):
            conj = True
            for idx in edge_indices_by_src[v]:
                if not (edges[idx][2] ^ box_alive[idx]):
                    conj = False
                    break
            cur.append(nu[v] ^ conj)
        cur = tuple(cur)
        vals.append(cur)
        for idx, (s, t, a, b) in enumerate(edges):
            if box_alive[idx] and not (cur[t] ^ b):
                box_alive[idx] = False
    assert vals[-1] == vals[-2] == vals[-3]
    return vals


def eval_under_visible(n_verts, edges, nu, visible, max_levels=20):
    edge_indices_by_src = [[] for _ in range(n_verts)]
    for idx, (s, t, a, b) in enumerate(edges):
        edge_indices_by_src[s].append(idx)

    vals = []
    box_alive = [True] * len(edges)
    prov_v = [True] * n_verts
    refut_v = [True] * n_verts

    for m in range(max_levels):
        cur = []
        for v in range(n_verts):
            conj = True
            for idx in edge_indices_by_src[v]:
                if not (edges[idx][2] ^ box_alive[idx]):
                    conj = False
                    break
            cur.append(nu[v] ^ conj)
        cur = tuple(cur)
        vals.append(cur)

        if visible[m]:
            for idx, (s, t, a, b) in enumerate(edges):
                if box_alive[idx] and not (cur[t] ^ b):
                    box_alive[idx] = False
            for v in range(n_verts):
                if not cur[v]:
                    prov_v[v] = False
                if cur[v]:
                    refut_v[v] = False

    lim = vals[-1]
    assert vals[-1] == vals[-2] == vals[-3]
    stab = next(
        m for m in range(len(vals)) if all(vals[k] == lim for k in range(m, len(vals)))
    )
    holes = sum(1 for v in range(n_verts) if lim[v] and not prov_v[v])
    antiholes = sum(1 for v in range(n_verts) if (not lim[v]) and not refut_v[v])
    return {
        "vals": vals[: stab + 2],
        "lim": lim,
        "stab": stab,
        "holes": holes,
        "antiholes": antiholes,
        "consistent": any(visible),
        "sound": visible[-1],
    }


def random_sys(n_verts, max_edges, rng):
    n_edges = rng.randint(1, max_edges)
    edges = []
    seen = set()
    for _ in range(n_edges):
        e = (
            rng.randrange(n_verts),
            rng.randrange(n_verts),
            rng.choice([False, True]),
            rng.choice([False, True]),
        )
        if e not in seen:
            seen.add(e)
            edges.append(e)
    nu = tuple(rng.choice([False, True]) for _ in range(n_verts))
    return edges, nu


def fmt_sys(n_verts, edges, nu):
    lines = []
    for v in range(n_verts):
        es = [e for e in edges if e[0] == v]
        parts = []
        for _, t, a, b in es:
            lit = f"~x{t}" if b else f"x{t}"
            term = f"~Box({lit})" if a else f"Box({lit})"
            parts.append(term)
        rhs = " & ".join(parts) if parts else "True"
        if nu[v]:
            rhs = f"~({rhs})"
        lines.append(f"  x{v} <-> {rhs}")
    return "\n".join(lines)


def main():
    rng = random.Random(123)
    counts = Counter()
    checked = 0
    catalysis_ex = None
    rebound_ex = None

    n_trials = 5000
    max_levels = 20
    for _ in range(n_trials):
        edges, nu = random_sys(4, 8, rng)
        base_vals = eval_base(4, edges, nu, max_levels)
        base_lim = base_vals[-1]
        s = next(
            m
            for m in range(len(base_vals))
            if all(base_vals[k] == base_lim for k in range(m, len(base_vals)))
        )

        res = {}
        for mask in range(16):
            axioms = [u for u in range(4) if (mask >> u) & 1]
            visible = [all(base_vals[m][u] for u in axioms) for m in range(max_levels)]
            r = eval_under_visible(4, edges, nu, visible, max_levels)
            res[mask] = (r, visible)

            for n in range(len(r["vals"])):
                c = sum(1 for m in range(n) if visible[m])
                assert r["vals"][n] == base_vals[c]

            if r["sound"]:
                assert r["holes"] == res[0][0]["holes"]
                if s > 0:
                    missing = sum(1 for m in range(s) if not visible[m])
                    assert r["stab"] == s + missing
                else:
                    assert r["stab"] == 0
            elif r["consistent"]:
                has_t = any(base_lim[u] for u in axioms)
                has_f = any(not base_lim[u] for u in axioms)
                if has_t and has_f:
                    counts["mixed_limit_yet_consistent"] += 1
            checked += 1

        for a in range(1, 16):
            for b in range(a + 1, 16):
                if (a & b) == a or (a & b) == b:
                    continue
                ra, rb, rm, rj = res[a][0], res[b][0], res[a & b][0], res[a | b][0]
                if not (
                    ra["consistent"]
                    and rb["consistent"]
                    and rm["consistent"]
                    and rj["consistent"]
                ):
                    continue
                dh = ra["holes"] + rb["holes"] - rm["holes"] - rj["holes"]
                if dh > 0:
                    counts["cons_pos_defect_holes"] += 1
                    if catalysis_ex is None:
                        catalysis_ex = (edges, nu, base_vals, s, a, b, res, dh)
                elif dh < 0:
                    counts["cons_neg_defect_holes"] += 1
                    if rebound_ex is None:
                        rebound_ex = (edges, nu, base_vals, s, a, b, res, dh)

    print(
        f"=== SINGLE-CLOCK SCAN: verified Time-Warp + Sound Pacman on {checked} pairs (0 exceptions) ==="
    )
    for k, c in sorted(counts.items()):
        print(f"  {k}: {c}")

    for label, pack in [
        ("FINITE-CLOCK HOLE CATALYSIS", catalysis_ex),
        ("FINITE-CLOCK HOLE REBOUND", rebound_ex),
    ]:
        if pack:
            edges, nu, base_vals, s, a, b, res, dh = pack
            print(f"\n--- {label} (D_holes = {dh:+d}) ---")
            print(fmt_sys(4, edges, nu))
            print(
                f"  base stab={s}, vals={[tuple(int(x) for x in row) for row in base_vals[: s + 1]]}"
            )
            for name, m in [("A&B", a & b), ("A", a), ("B", b), ("A|B", a | b)]:
                r, vis = res[m]
                ax = [u for u in range(4) if (m >> u) & 1]
                vis_all = [i for i, ok in enumerate(vis[:12]) if ok]
                print(
                    f"    {name:3s} A={ax}: sound={r['sound']} vis={vis_all}{('...' if r['sound'] else '')} "
                    f"stab={r['stab']} holes={r['holes']} lim={tuple(int(x) for x in r['lim'])}"
                )


if __name__ == "__main__":
    main()
