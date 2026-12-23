r"""
Two-clock / bimodal GL scan (`MSys` with Box0 and Box1) and common-domain separations.

Experiment A: Box0 ticks on omega, Box1 ticks on sound skip clocks omega \ M
for M subseteq {0, 1, 2}. Demonstrates sound vacuum ignition, limit flips,
signed hole defects (D_holes1 > 0 and < 0), and the surviving Interval Law
(max changes per vertex <= 2). Note: elapsed stab and arbitrary-skip D_stab
are reported separately from the common-domain separations in Experiment C.

Experiment B: disjoint infinite clocks (W0 = evens, W1 = odds, W0 cap W1 = empty).
Demonstrates shared unprovable holes alongside Disjoint Infinite-Clock Consensus
(0/5000 opposite provability verdicts).

Experiment C: verified common-domain and common-coordinate two-clock separations
(matching Parallaxis.Separations):
  - Sound-vertex defect separation: negative stabilization defect D = -4 on Finset(SoundVertSync S), where
    1-clock is proved >= 0 (MSys.defect_stabField_nonneg).
  - Below-base defect separation: negative stabilization defect D = -9 on below-base skip sets Finset(Fin s_sync),
    where 1-clock is an exact valuation (MSys.defect_belowBaseStabField_eq_zero).
  - Active-change separation: schedule-independent activeChanges = 4 > 2 + 1 = 3 on 2 vertices under Con(T),
    beating the universal 1-clock ceiling MSys.card_activeChanges_oneClock_le.
"""

import random
from collections import Counter


def eval_bimodal(n_verts, edges, nu, vis0, vis1, max_levels=25):
    edge_indices_by_src = [[] for _ in range(n_verts)]
    for idx, (s, t, a, b, c) in enumerate(edges):
        edge_indices_by_src[s].append(idx)

    vals = []
    box_alive = [True] * len(edges)
    prov0 = [True] * n_verts
    refut0 = [True] * n_verts
    prov1 = [True] * n_verts
    refut1 = [True] * n_verts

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

        for idx, (s, t, a, b, c) in enumerate(edges):
            if box_alive[idx]:
                tick = vis0[m] if c == 0 else vis1[m]
                if tick and not (cur[t] ^ b):
                    box_alive[idx] = False
        if vis0[m]:
            for v in range(n_verts):
                if not cur[v]:
                    prov0[v] = False
                if cur[v]:
                    refut0[v] = False
        if vis1[m]:
            for v in range(n_verts):
                if not cur[v]:
                    prov1[v] = False
                if cur[v]:
                    refut1[v] = False

    lim = vals[-1]
    assert vals[-1] == vals[-2] == vals[-3]
    stab = next(
        m for m in range(len(vals)) if all(vals[k] == lim for k in range(m, len(vals)))
    )
    active = sum(1 for m in range(1, stab + 1) if vals[m] != vals[m - 1])
    changes_per_v = [
        sum(1 for m in range(1, stab + 1) if vals[m][v] != vals[m - 1][v])
        for v in range(n_verts)
    ]
    holes0 = sum(1 for v in range(n_verts) if lim[v] and not prov0[v])
    holes1 = sum(1 for v in range(n_verts) if lim[v] and not prov1[v])
    return {
        "vals": vals[: stab + 2],
        "lim": lim,
        "stab": stab,
        "active": active,
        "max_changes": max(changes_per_v) if changes_per_v else 0,
        "changes_per_v": changes_per_v,
        "holes0": holes0,
        "holes1": holes1,
        "prov0": tuple(prov0),
        "refut0": tuple(refut0),
        "prov1": tuple(prov1),
        "refut1": tuple(refut1),
    }


def random_bimodal(n_verts, max_edges, rng):
    n_edges = rng.randint(2, max_edges)
    edges = []
    seen = set()
    for _ in range(n_edges):
        e = (
            rng.randrange(n_verts),
            rng.randrange(n_verts),
            rng.choice([False, True]),
            rng.choice([False, True]),
            rng.choice([0, 1]),
        )
        if e not in seen:
            seen.add(e)
            edges.append(e)
    nu = tuple(rng.choice([False, True]) for _ in range(n_verts))
    return edges, nu


def fmt_bimodal(n_verts, edges, nu):
    lines = []
    for v in range(n_verts):
        es = [e for e in edges if e[0] == v]
        parts = []
        for _, t, a, b, c in es:
            lit = f"~x{t}" if b else f"x{t}"
            box = f"Box{c}({lit})"
            term = f"~{box}" if a else box
            parts.append(term)
        rhs = " & ".join(parts) if parts else "True"
        if nu[v]:
            rhs = f"~({rhs})"
        lines.append(f"  x{v} <-> {rhs}")
    return "\n".join(lines)


def check_common_domain_separations():
    max_levels = 20
    vis_all = [True] * max_levels

    # D1A: Sound base-vertex axiom lattice Finset(SoundVertSync S)
    sv_edges = [
        (3, 3, True, False, 1),
        (0, 0, True, True, 0),
        (0, 1, False, True, 0),
        (0, 3, False, True, 1),
        (1, 3, True, True, 0),
        (2, 3, True, False, 0),
        (3, 2, True, True, 1),
        (2, 0, True, True, 1),
        (1, 2, False, True, 1),
    ]
    sv_nu = (True, False, False, False)
    r_sync = eval_bimodal(4, sv_edges, sv_nu, vis_all, vis_all, max_levels)
    assert r_sync["stab"] == 3 and r_sync["lim"] == (True, False, True, True)
    full_sync = list(r_sync["vals"]) + [r_sync["lim"]] * (
        max_levels - len(r_sync["vals"])
    )
    stabs_sv = {}
    for label, ax in [
        ("{0}", [0]),
        ("{0,2}", [0, 2]),
        ("{0,3}", [0, 3]),
        ("{0,2,3}", [0, 2, 3]),
    ]:
        vis1 = [all(full_sync[m][u] for u in ax) for m in range(max_levels)]
        stabs_sv[label] = eval_bimodal(4, sv_edges, sv_nu, vis_all, vis1, max_levels)[
            "stab"
        ]
    d_sv = stabs_sv["{0,2}"] + stabs_sv["{0,3}"] - stabs_sv["{0}"] - stabs_sv["{0,2,3}"]
    assert (
        stabs_sv["{0}"],
        stabs_sv["{0,2}"],
        stabs_sv["{0,3}"],
        stabs_sv["{0,2,3}"],
    ) == (5, 1, 1, 1)
    assert d_sv == -4

    # D1B: Below-base skip sets Finset(Fin s_sync), s_sync = 4
    bb_edges = [
        (2, 1, True, True, 1),
        (2, 1, True, True, 0),
        (1, 1, False, True, 1),
        (0, 0, False, False, 0),
        (0, 1, True, False, 1),
        (2, 0, True, False, 0),
        (1, 0, True, False, 1),
        (2, 2, False, False, 1),
    ]
    bb_nu = (True, False, True)
    r_bb_sync = eval_bimodal(3, bb_edges, bb_nu, vis_all, vis_all, max_levels)
    assert r_bb_sync["stab"] == 4
    stabs_bb = {}
    for label, skip in [
        ("{2,3}", {2, 3}),
        ("{0,2,3}", {0, 2, 3}),
        ("{1,2,3}", {1, 2, 3}),
        ("{0,1,2,3}", {0, 1, 2, 3}),
    ]:
        vis1 = [m not in skip for m in range(max_levels)]
        stabs_bb[label] = eval_bimodal(3, bb_edges, bb_nu, vis_all, vis1, max_levels)[
            "stab"
        ]
    d_bb = (
        stabs_bb["{0,2,3}"]
        + stabs_bb["{1,2,3}"]
        - stabs_bb["{2,3}"]
        - stabs_bb["{0,1,2,3}"]
    )
    assert (
        stabs_bb["{2,3}"],
        stabs_bb["{0,2,3}"],
        stabs_bb["{1,2,3}"],
        stabs_bb["{0,1,2,3}"],
    ) == (6, 3, 2, 8)
    assert d_bb == -9

    # Schedule-independent activeChanges separation on 2 vertices under Con(T)
    gc_edges = [
        (0, 1, False, False, 1),
        (0, 0, True, True, 1),
        (1, 0, False, False, 0),
        (1, 0, True, True, 0),
    ]
    gc_nu = (True, False)
    vis_m0 = [m != 0 for m in range(max_levels)]
    r_gc = eval_bimodal(2, gc_edges, gc_nu, vis_all, vis_m0, max_levels)
    assert r_gc["stab"] == 4 and r_gc["active"] == 4

    print("\n=== VERIFIED COMMON-DOMAIN & ACTIVE-CHANGE TWO-CLOCK SEPARATIONS ===")
    print(
        f"  soundVert (soundVertNegSys on Finset(SoundVertSync)): stabs=(5, 1, 1, 1), D_stab={d_sv} < 0 (1-clock >= 0)"
    )
    print(
        f"  belowBase (belowBaseNegSys on Finset(Fin 4)):         stabs=(6, 3, 2, 8), D_stab={d_bb} < 0 (1-clock == 0)"
    )
    print(
        f"  grayCode  (grayCodeSys on Fin 2 under Con(T)):        activeChanges={r_gc['active']} > 2+1 "
        f"(1-clock <= 3 for every clock W)"
    )


def main():
    rng = random.Random(77)
    max_levels = 24
    vis_all = [True] * max_levels

    skip_masks = list(range(8))
    vis_by_m = {
        mask: [not bool((mask >> m) & 1) if m < 3 else True for m in range(max_levels)]
        for mask in skip_masks
    }

    counts = Counter()
    best_excess_delay = (0, None)
    best_pos_d_holes1 = (0, None)
    best_neg_d_holes1 = (0, None)
    best_neg_d_stab = (0, None)
    max_changes = 0
    max_active = 0
    max_stab = 0

    n_trials = 15000
    n_verts = 3
    for _ in range(n_trials):
        edges, nu = random_bimodal(n_verts, 7, rng)
        res = {
            m: eval_bimodal(n_verts, edges, nu, vis_all, vis_by_m[m], max_levels)
            for m in skip_masks
        }
        base = res[0]

        for m in skip_masks[1:]:
            r = res[m]
            pop = m.bit_count()
            max_changes = max(max_changes, r["max_changes"])
            max_active = max(max_active, r["active"])
            max_stab = max(max_stab, r["stab"])
            if r["lim"] != base["lim"]:
                counts["sound_flips_limit"] += 1
            if r["stab"] > base["stab"] + pop:
                counts["sound_excess_delay"] += 1
                excess = r["stab"] - (base["stab"] + pop)
                if excess > best_excess_delay[0]:
                    best_excess_delay = (excess, (edges, nu, res, m))
            if r["stab"] < base["stab"]:
                counts["sound_accelerates_stab"] += 1

        for a in range(1, 8):
            for b in range(a + 1, 8):
                if (a & b) == a or (a & b) == b:
                    continue
                ra, rb, rm, rj = res[a], res[b], res[a & b], res[a | b]
                dh1 = ra["holes1"] + rb["holes1"] - rm["holes1"] - rj["holes1"]
                ds = ra["stab"] + rb["stab"] - rm["stab"] - rj["stab"]
                if dh1 > 0:
                    counts["sound_pos_d_holes1"] += 1
                    if dh1 > best_pos_d_holes1[0]:
                        best_pos_d_holes1 = (dh1, (edges, nu, res, (a, b)))
                elif dh1 < 0:
                    counts["sound_neg_d_holes1"] += 1
                    if -dh1 > best_neg_d_holes1[0]:
                        best_neg_d_holes1 = (-dh1, (edges, nu, res, (a, b)))
                if ds < 0:
                    counts["sound_neg_d_stab"] += 1
                    if -ds > best_neg_d_stab[0]:
                        best_neg_d_stab = (-ds, (edges, nu, res, (a, b)))

    assert max_changes <= 2
    assert max_active <= 2 * n_verts
    print(
        f"=== TWO-CLOCK SOUND-SKIP SCAN ({n_trials} 3-vertex systems, M subseteq {{0,1,2}}) ==="
    )
    for k, c in sorted(counts.items()):
        print(f"  {k}: {c}")
    print(f"  max_changes per vertex (Interval Law <= 2): {max_changes}")
    print(
        f"  max activeChanges on 3 vertices (1-clock <= 4, universal <= 6): {max_active}"
    )
    print(
        f"  max elapsed stab on 3 vertices with |M|<=3 (1-clock skip-budget <= 7): {max_stab}"
    )

    if best_excess_delay[1]:
        edges, nu, res, m = best_excess_delay[1]
        sk = [i for i in range(3) if (m >> i) & 1]
        print(
            f"\n--- VACUUM IGNITION / EXCESS STABILIZATION DELAY (+{best_excess_delay[0]}, M={sk}) ---"
        )
        print(fmt_bimodal(n_verts, edges, nu))
        for label, mk in [("M=[]", 0), (f"M={sk}", m)]:
            r = res[mk]
            print(
                f"  {label}: stab={r['stab']} active={r['active']} holes0={r['holes0']} holes1={r['holes1']} "
                f"lim={tuple(int(x) for x in r['lim'])} vals={[tuple(int(x) for x in row) for row in r['vals'][: r['stab'] + 1]]}"
            )

    for title, pack in [
        (
            f"SOUND HOLE CATALYSIS (D_holes1 = +{best_pos_d_holes1[0]})",
            best_pos_d_holes1[1],
        ),
        (
            f"SOUND HOLE REBOUND (D_holes1 = -{best_neg_d_holes1[0]})",
            best_neg_d_holes1[1],
        ),
        (
            f"ARBITRARY-SKIP NEGATIVE STAB DEFECT (D_stab = -{best_neg_d_stab[0]})",
            best_neg_d_stab[1],
        ),
    ]:
        if pack:
            edges, nu, res, (a, b) = pack
            print(f"\n--- {title} ---")
            print(fmt_bimodal(n_verts, edges, nu))
            for name, mk in [
                ("M_A&M_B", a & b),
                ("M_A", a),
                ("M_B", b),
                ("M_A|M_B", a | b),
            ]:
                r = res[mk]
                sk = [i for i in range(3) if (mk >> i) & 1]
                print(
                    f"  {name:7s} M={str(sk):9s}: stab={r['stab']} active={r['active']} holes0={r['holes0']} holes1={r['holes1']} "
                    f"lim={tuple(int(x) for x in r['lim'])}"
                )

    vis_even = [m % 2 == 0 for m in range(max_levels)]
    vis_odd = [m % 2 == 1 for m in range(max_levels)]
    comp_max_stab = 0
    comp_max_active = 0
    comp_max_changes = 0
    shared_holes = 0
    split_truth = 0
    for _ in range(5000):
        edges, nu = random_bimodal(n_verts, 7, rng)
        r = eval_bimodal(n_verts, edges, nu, vis_even, vis_odd, max_levels)
        comp_max_stab = max(comp_max_stab, r["stab"])
        comp_max_active = max(comp_max_active, r["active"])
        comp_max_changes = max(comp_max_changes, r["max_changes"])
        if any(
            r["lim"][v] and (not r["prov0"][v]) and (not r["prov1"][v])
            for v in range(n_verts)
        ):
            shared_holes += 1
        if any(
            (r["prov0"][v] and r["refut1"][v]) or (r["prov1"][v] and r["refut0"][v])
            for v in range(n_verts)
        ):
            split_truth += 1

    assert split_truth == 0
    assert comp_max_changes <= 2
    print("\n=== DISJOINT INFINITE CLOCKS (W0=even, W1=odd, 5000 3-vertex systems) ===")
    print(f"  max elapsed stab: {comp_max_stab}, max activeChanges: {comp_max_active}")
    print(f"  max changes per vertex: {comp_max_changes}")
    print(f"  systems with shared unprovable holes: {shared_holes}/5000")
    print(f"  opposite provability verdicts (Consensus Law): {split_truth}/5000")

    check_common_domain_separations()


if __name__ == "__main__":
    main()
