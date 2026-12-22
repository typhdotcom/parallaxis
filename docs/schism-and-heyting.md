# Quantified Schism and 2D Heyting Parallax

Two distinct extensions break the classical 1D multi-clock ceilings: crossing the stabilization wall into two-variable quantified provability logic shatters disjoint infinite-clock consensus, and lifting timelines `(ℕ, <)` to 2D Heyting–GL frames `(W, ≤, acc)` creates spatial parallax under zero 1D ruler lag and unbounded Gödel oscillation on nonflat frames.

## Quantified infinite-clock schism and 2D Heyting–GL frames

<!-- finding:schism_and_heyting_parallax -->

In two-variable quantified provability logic `QFm`, `parity` shatters
infinite-clock consensus between `oddClock` and `evenPosClock`; on 2D
Heyting–GL frames with `(□_i, □_c)`, ruler-locked frames still exhibit spatial
parallax, flatness preserves the 2-flip Interval Law, and nonflat ruler-locked
sawtooth frames let the Gödel sentence flip `N` times while crossed laws
characterize full trace freedom on finite frames.

<!-- /finding -->

In [`Parallaxis/Schism.lean`](../Parallaxis/Schism.lean), on the self-contained two-variable quotation language `QFm` evaluated over `ℕ`, the explicit sentence `parity` holds at `0` and all odd levels while failing at all positive even levels ([`holds_parity_nat`](../Parallaxis/Schism.lean#L199 "lean:Parallaxis.Schism.holds_parity_nat")). Consequently, [`infinite_clock_schism`](../Parallaxis/Schism.lean#L241-L246 "lean:Parallaxis.Schism.infinite_clock_schism") shows two disjoint infinite clocks (`oddClock` and `evenPosClock`) permanently prove vs. refute `parity`. (This level-semantic result on `QFm` is separate from the letterless arithmetical bridge in [`Parallaxis/Arith.lean`](../Parallaxis/Arith.lean), which does not realize `parity` or even/odd clocks.)

In [`Parallaxis/Heyting.lean`](../Parallaxis/Heyting.lean), a Heyting–GL frame `(W, ≤, acc)` pairs the constructive box `□_i` (all `acc`-successors) with the classical box `□_c` (`≤`-maximal `acc`-successors):

- **Ruler-locked spatial parallax**: on the 5-world frame `parallaxFrame5`, `□_c^n ⊥ ↔ □_i^n ⊥` holds at every world and every `n : ℕ` ([`parallaxFrame5_rulerLock`](../Parallaxis/Heyting.lean#L496 "lean:Parallaxis.Heyting.parallaxFrame5_rulerLock")), yet coupling `□_i` and `□_c` creates a purely constructive hole and flips a synchronized-true sentence to false ([`rulerLocked_bimodal_ignition`](../Parallaxis/Heyting.lean#L541-L547 "lean:Parallaxis.Heyting.rulerLocked_bimodal_ignition")).
- **2D Interval Law dichotomy**: on flat (`acc`-preserving along `≤`) frames, embedded conjunctive `MSys` still obey the 2-flip Interval Law along every `acc`-chain ([`flat_heyting_card_chainChanges_le_two`](../Parallaxis/Heyting.lean#L747-L750 "lean:Parallaxis.Heyting.flat_heyting_card_chainChanges_le_two")). Allowing `acc`-drop along `≤`—while retaining exact ruler lock—lets the single-vertex Gödel sentence `x₀ ↔ ¬□_i x₀` flip `N` times along a chain in `sawtoothFrame N` for every `N : ℕ` ([`sawtooth_shatters_interval_law`](../Parallaxis/Heyting.lean#L945-L950 "lean:Parallaxis.Heyting.sawtooth_shatters_interval_law")).

In [`Parallaxis/Fork.lean`](../Parallaxis/Fork.lean), [`TraceLaw.lean`](../Parallaxis/TraceLaw.lean), and [`ForkOrder.lean`](../Parallaxis/ForkOrder.lean), fork frames satisfy the crossed laws `I(I^k ⊥ ∨ ¬I⊥) → I^(k+1) ⊥`; on finite ruler-locked frames validity of all crossed laws is equivalent to realizing every Boolean Gödel trace down consecutive positive ranks ([`HFrame.crossed_iff_allTraces`](../Parallaxis/TraceLaw.lean#L112-L113 "lean:Parallaxis.Heyting.HFrame.crossed_iff_allTraces")), and every countable fork mask agrees with [`Incomplete`](https://github.com/typhdotcom/incomplete)`.CheckerStack.fits` on uniform checker-word implications. In [`Parallaxis/Endogenous.lean`](../Parallaxis/Endogenous.lean), the marginal frequency ledger `seedBias p + binEntropy p ≥ log 2` contrasts flat frames (`seedBias → log 2`) against ruler-locked sawtooth chains (`seedBias = 0`, `binEntropy = log 2`).

The quantified infinite-clock schism and the flat-vs.-sawtooth 2D Heyting Interval Law dichotomy are independently verified through [`Headline.quantified_schism_and_heyting_interval_dichotomy`](../comparator/Solution.lean#L348-L362 "lean:Headline.quantified_schism_and_heyting_interval_dichotomy").
