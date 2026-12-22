# Multi-Clock Dynamics, Rigidity, and Synchronization

A clock `W : Clock` (`ℕ → Bool`) marks the visible levels of a theory extension over `ω`. Comparing single-clock systems against desynchronized multi-clock systems reveals a sharp divide: single-clock systems obey exact Mostowski-collapse rigidity, whereas any desynchronization between two infinite clocks induces limit flips, hole shifts, and super-single-clock transition counts—while still obeying the multi-clock Interval Law and disjoint infinite-clock consensus.

## Single-clock Time-Warp, multi-clock Interval Law, and consensus

<!-- finding:timewarp_interval_consensus -->

Single-clock systems obey exact Mostowski-collapse Time-Warp (infinite clocks
preserve limits and holes identically, sound base-vertex stabilization defects
are nonnegative), while arbitrary finite multi-clock conjunctive systems
satisfy the 2-flip per-vertex Interval Law, the `2 * |V|` active-change
ceiling, and disjoint infinite-clock consensus.

<!-- /finding -->

In [`Parallaxis/Basic.lean`](../Parallaxis/Basic.lean), a finite multi-clock conjunctive system [`MSys`](../Parallaxis/Basic.lean#L32 "lean:Parallaxis.MSys") tags each edge with a clock `clk : E → C` and evaluates boxed-literal survival recursively via [`MSys.boxesAt`](../Parallaxis/Basic.lean#L50 "lean:Parallaxis.MSys.boxesAt") and [`MSys.val`](../Parallaxis/Basic.lean#L57 "lean:Parallaxis.MSys.val").

- **Single-clock rigidity** ([`Parallaxis/TimeWarp.lean`](../Parallaxis/TimeWarp.lean)): [`MSys.val_timeWarp`](../Parallaxis/TimeWarp.lean#L161-L162 "lean:Parallaxis.MSys.val_timeWarp") proves `S.val1 W n v = S.valBase (ticks W n) v` for every clock `W`. Consequently, infinite clocks preserve limits, provability, and holes identically ([`MSys.limit_eq_of_isInfinite`](../Parallaxis/TimeWarp.lean#L192-L193 "lean:Parallaxis.MSys.limit_eq_of_isInfinite")), sound base-vertex stabilization fields have nonnegative [`Descent`](https://github.com/typhdotcom/descent) defect ([`MSys.defect_stabField_nonneg`](../Parallaxis/TimeWarp.lean#L425-L427 "lean:Parallaxis.MSys.defect_stabField_nonneg")), below-base skip sets have identically zero defect, and active state-change levels are capped at `|V| + 1`.
- **Multi-clock Interval Law and consensus** ([`Parallaxis/Interval.lean`](../Parallaxis/Interval.lean)): for arbitrary clock families `W : C → Clock`, every vertex flips at most twice ([`MSys.card_changes_le_two`](../Parallaxis/Interval.lean#L190-L191 "lean:Parallaxis.MSys.card_changes_le_two")), total active state-change levels are at most `2 * |V|` ([`MSys.card_activeChanges_le_two_mul`](../Parallaxis/Interval.lean#L214-L216 "lean:Parallaxis.MSys.card_activeChanges_le_two_mul")), and no two infinite clocks—even disjoint ones—can render opposite provability verdicts on any vertex ([`MSys.infinite_clock_consensus`](../Parallaxis/Interval.lean#L307-L309 "lean:Parallaxis.MSys.infinite_clock_consensus")).

Time-Warp, the 2-flip and `2 * |V|` bounds, and disjoint infinite-clock consensus are independently verified through [`Headline.interval_law_timewarp_and_consensus`](../comparator/Solution.lean#L31-L43 "lean:Headline.interval_law_timewarp_and_consensus"). Concrete two-clock witnesses (Vacuum Ignition, Sound Hole Catalysis `+3`, Sound Hole Rebound `-4`, common-domain negative stabilization defects, and Gray-code `activeChanges = 4` beating the single-clock cap `3`) live in [`Parallaxis/Witnesses.lean`](../Parallaxis/Witnesses.lean) and [`Parallaxis/Separations.lean`](../Parallaxis/Separations.lean).

## General `MGSys` optimality, Synchronization Dichotomy, and majority error correction

<!-- finding:mgsys_and_sync_dichotomy -->

General Boolean multi-clock systems `MGSys` satisfy the parameterwise-sharp
ceiling `if |V| = 0 then 0 else |C| * (|V| + 1)` attained for every `(n, k)`
on infinite clocks; for infinite clock pairs `(W₀, W₁)`, `W₀ ≠ W₁` is
equivalent to limit flips, hole shifts, and exceeding `|V| + 1` active
changes; vacuum ignition holds iff `firstTick W₀ ≠ firstTick W₁`; and
`2t + 1` majority encoding recovers exact traces up to `t` rogue clocks while
freezing at `t + 1` frozen clocks.

<!-- /finding -->

In [`Parallaxis/General.lean`](../Parallaxis/General.lean), allowing arbitrary Boolean combinations of boxed literals ([`MGSys`](../Parallaxis/General.lean#L49 "lean:Parallaxis.MGSys")) yields the exact parameterwise ceiling [`MGSys.card_activeChanges_le_sharp`](../Parallaxis/General.lean#L227-L229 "lean:Parallaxis.MGSys.card_activeChanges_le_sharp") (`if |V| = 0 then 0 else |C| * (|V| + 1)`), attained for every `(n, k)` on infinite clocks by [`mgsys_attains_sharp_bound`](../Parallaxis/General.lean#L492-L495 "lean:Parallaxis.mgsys_attains_sharp_bound").

In [`Parallaxis/Completion.lean`](../Parallaxis/Completion.lean):

- [`parallaxis_tfae`](../Parallaxis/Completion.lean#L1247-L1257 "lean:Parallaxis.parallaxis_tfae") proves a 5-way `List.TFAE` for any infinite clock pair `(W₀, W₁)`: `W₀ ≠ W₁` is equivalent to a limit flip on some bimodal `MSys`, a `W₀`-hole shift, a `W₁`-hole shift, and an `MGSys` exceeding `|V| + 1` active changes.
- [`vacuumIgnition_iff_firstTick_ne`](../Parallaxis/Completion.lean#L1453-L1454 "lean:Parallaxis.vacuumIgnition_iff_firstTick_ne") proves a synchronized-dead vacuum can be ignited iff `firstTick W₀ ≠ firstTick W₁`.
- [`majEncode_exact_recovery`](../Parallaxis/Completion.lean#L1627-L1630 "lean:Parallaxis.majEncode_exact_recovery") and [`majEncode_freezes_at_threshold`](../Parallaxis/Completion.lean#L1711-L1713 "lean:Parallaxis.majEncode_freezes_at_threshold") prove that `2 * t + 1` majority encoding recovers exact traces up to `t` rogue clocks while freezing permanently at frame `0` when `t + 1` clocks freeze.

The parameterwise `MGSys` bound/attainment and the synchronization dichotomy are independently verified through [`Headline.mgsys_sharp_ceiling_and_sync_dichotomy`](../comparator/Solution.lean#L59-L76 "lean:Headline.mgsys_sharp_ceiling_and_sync_dichotomy").
