# Empirical Scans and Quantum Testbeds

The Python scripts under `experiments/` are standalone numerical and exhaustive-scan testbeds used to discover witnesses, cross-check finite regimes, and falsify candidate generalizations. They are independent of the Lean proof chain.

## Classical clock, frame, and cycle scans

Run the five discrete scans with `nu tasks.nu experiments`:

- [`experiments/single_clock.py`](../experiments/single_clock.py) — checks both single-clock negative controls (`singleSkipCtrl`, `chainCtrl`), verifies Time-Warp, infinite-clock rigidity, and single-clock ceilings across 80,000 `(system, axiom-set)` pairs, and locates finite-clock hole catalysis and rebound.
- [`experiments/two_clock.py`](../experiments/two_clock.py) — scans 15,000 3-vertex bimodal systems on `M ⊆ {0, 1, 2}` and 5,000 systems on disjoint even/odd infinite clocks, checking `soundVertNegSys`, `belowBaseNegSys`, and `grayCodeSys`.
- [`experiments/heyting_parallax.py`](../experiments/heyting_parallax.py) — checks `parallaxFrame5` ruler lock, purely constructive holes, bimodal `HSys` ignition, and `sawtoothFrame N` Gödel oscillation.
- [`experiments/fork_scan.py`](../experiments/fork_scan.py) — enumerates all 32 fork masks through height five, checker word pairs, crossed laws, and Gödel traces.
- [`experiments/cycles.py`](../experiments/cycles.py) — checks all twist words through length ten against the bimodal evaluator, suffix assignments with bounded delays through length five, and seeded irregular fair schedules.

## Quantum falsification and radial HaPPY testbeds

Run with `nu tasks.nu quantum` and `nu tasks.nu radial` (via `uv` + `numpy`):

- [`experiments/quantum_testbed.py`](../experiments/quantum_testbed.py) — numerical falsification suite across four finite-dimensional models: 3-qutrit ADH reference-decoupling certificates vs. unrecoverable negative controls and `[[5,1,3]]` HaPPY syndrome/skew sweeps; mutually-gated Page–Wootters / Wheeler–DeWitt deadlock with explicit Feynman–Kitaev constraint checks (`||H_FK |Ψ⟩|| ≤ 1e-10` vs. static non-history control); unitary 4-qubit Ising vs. 3-level causal-record CPTP two-clock vacuum ignition; and binary-chain flip density vs. 4-qubit entanglement / 1-body marginal / 2-body interaction energy (`⟨H_int⟩` shifting from `-2` to `0`, rejecting blanket local-energy invariance).
- [`experiments/radial_happy.py`](../experiments/radial_happy.py) — exact recursive Choi contraction for 2-layer (25-clock) and 3-layer (125-clock) radial `[[5,1,3]]` HaPPY trees, cross-checked against brute-force `512 × 512` dense evolution on a 2-layer 9-qubit tree (`||ρ_hier - ρ_dense||_F = 4.92e-16`), separating full-channel Choi certificates (spectrum `[3/16, 3/16, 3/16, 7/16]` at the stretched horizon), internal wire marginals (`I / 2`), and standalone pure-input probes.
