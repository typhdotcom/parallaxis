State: RETURNED
Turn: worker
Candidate: qrrnryxytsotwuskqptqrwyzzqoklzts / 58145b16454d8e2bae8420ac491681c5dad6f16e

# Objective and verdict

Returned: the quantum testbed executes and produces numerical results, but
three reproduced verification defects prevent acceptance as a falsification
suite. Fix the failure detection, the ADH recovery certificate, and the scope
of the local-energy diagnostic. These findings concern specific computations
and inferences; they do not adjudicate the broader physics program.

This candidate adds `experiments/quantum_testbed.py`, the `quantum` task, and
README coverage. No Lean definitions or proofs changed. This review modifies
only `REVIEW.md`; the worker owns the implementation and documentation fixes.

# Accepted foundation

- D1–D8 remain closed. Preserve the matching-domain comparisons, negative
  controls, Time-Warp, Interval Law, stabilization, and infinite-clock
  consensus in the existing Lean modules.
- Preserve `General.lean`'s exact parameterwise bound and attainment, and
  `Completion.lean`'s synchronization dichotomy, first-tick ignition criterion,
  and majority-recovery results with their stated assumptions.
- The arithmetic bridge realizes clock-indexed sentence families under its
  documented assumptions. Quantified schism and the Heyting constructions
  retain their separate semantic domains.
- Preserve Heyting ruler lock, spatial parallax, the sufficient flatness
  condition, and the universal finite sawtooth family. Preserve the endogenous
  clock correspondences, starvation and coupling witnesses, vacuum-immunity
  characterization, and frequency-based entropy results.
- Existing observer and entropy distinctions remain in force: hole status
  depends on its observer; marginal frequency does not determine temporal
  ordering. The new flip-density and conditional-entropy calculations are
  useful additions to that distinction.
- Keep the quantum investigation and its numerical constructions. This round
  requires discriminating checks and conclusions tied to their measurements,
  without a blanket demand to justify the entire physics program.

# Current drawers

## D9 — Incorrect channel outputs do not fail the suite

Status: open

Relevant code: `apply_kraus`, `run_testbed_1`, `run_testbed_3`, and `main` in
`experiments/quantum_testbed.py`; particularly the unconditional recovery
conclusions near lines 391–400. Constructor assertions check some matrices,
but the claimed recovery/freeze/ignition outcomes are mostly printed.

A disposable probe imported the module, replaced only

```python
q.apply_kraus = lambda rho, kraus: np.zeros_like(rho)
```

and called `q.main()` with normal assertions enabled. It returned successfully.
The output simultaneously contained:

```text
1 arbitrary Haar-random rogue clock ... F(evolved) = 0.0000000000
t=1 frozen/rogue clock gives EXACT recovery (F=1.0),
```

The mutation is a test of failure detection, not a proposed physical channel.
It demonstrates that invalid channel results and failed headline predictions
can leave the advertised suite successful.

A second probe replaced recovery with the trace-preserving identity channel
(`lambda rho, kraus: rho.copy()`). `run_testbed_1()` again returned successfully,
reporting one-rogue fidelity `0.0000466895` alongside the same exact-recovery
conclusion. Checking trace preservation alone would therefore be insufficient.

Required end state: compute named measurements, check state validity and the
expected numerical outcomes with explicit tolerances, and make failed checks
produce a nonzero exit. Success statements must depend on those checks. Keep
exploratory values distinguishable from asserted predictions. Cover the
recovery, freezing, clock-skew, deadlock, and ignition cases actually advertised
by the existing command; this does not require enlarging their physical scope.

Closure evidence: the unmodified `nu tasks.nu quantum` succeeds; the zero-output
channel mutation fails. A trace-preserving but incorrect recovery mutation,
such as returning the input state unchanged, must also fail the claimed
one-rogue recovery case. This separates state-validity checks from checks of
the intended dynamics. Preserve these fault-detection cases as maintained tests.

## D10 — The ADH reduced-state match does not certify erasure recovery

Status: open

Relevant code: `build_adh_qutrit_code` and the known-erasure block in
`run_testbed_1`, approximately lines 96–154 and 260–298.

The block compares an active pair's reduced state after a missed third-site
gate with its reduced state after all three product gates. Once the full
product gate implements the target logical operation, this equality follows
from invariance of partial trace under a unitary on the traced-out site. It
holds independently of whether the active pair retains logical information.
The analogous frozen-pair comparison has the same limitation.

A negative control using the production factors `u0 = Z`, `u1 = XZ`, and
`u2 = X²Z` passed both isometry and logical-X checks and the active-pair match:

```text
isometry residual:                         3.34e-16
full product gate vs. logical-X residual:  9.50e-16
active-pair evolved-match residual:        1.88e-16
active-pair difference for logical 0/1:    0
```

Construction: let `a = |0>`, choose normalized `b` with `XZ b = b`, set
`B = [a, u2 a, u2² a]`, and encode logical `|i>` as
`a ⊗ b ⊗ B|i>`. All logical information resides on the third site. Erasing it
leaves the same active-pair state for orthogonal logical inputs, so recovery
is impossible even though the current comparison passes. This finding does
not dispute the ADH code's recoverability; it identifies what its current
numerical check fails to establish.

Required end state: retain the reduced-state matches as appropriate checks,
and add a reference-decoupling certificate for each known erased site. Encode
half of a maximally entangled logical/reference pair and check
`rho_RE = rho_R ⊗ rho_E` for the erased site `E`. The correct ADH encoder must
pass and the negative-control encoder above must fail. This tests recovery
of quantum information, including its coherence. This criterion is given in
[ADH, section 3.2, equation 19](https://arxiv.org/html/1411.7041#S3.SS2).

Also correct the builder's return contract: its docstring promises recovery
Kraus operators, but its second return value is a one-by-one array containing
a Boolean diagnostic. Expose that diagnostic as such unless a recovery channel
is actually returned. Separate known-erasure and unknown-location-error checks.

Closure evidence: checked decoupling residuals for all three single-site
erasures, rejection of the unrecoverable encoder, and an accurate return
contract. Merely asserting the existing reduced-state equality does not close
this drawer.

## D11 — The one-site diagnostic misses local interaction-energy changes

Status: open

Relevant code: `run_testbed_4`, approximately lines 773–831. It computes
`max_i ||rho_i - I/2||` and labels the result a firewall diagnostic, with
comments inferring zero local energy disturbance from that quantity.

On the actual initial state and first production step
`U_intra_4 @ U_cut_4`, the local two-body observable

```text
H = -Z0 Z1 - Z2 Z3
```

has the following expectations:

```text
step 0: <H> = -2,  max single-site deviation = 3.14e-16
step 1: <H> =  0,  max single-site deviation = 7.85e-16
```

The existing diagnostic correctly establishes unchanged single-qubit
marginals, and therefore unchanged expectations of one-body observables. It
does not establish unchanged expectations of local interaction terms. The
counterexample establishes that limitation; it does not itself establish a
firewall.

Required end state: preserve the one-site result and add this two-body energy
change as a maintained negative control. Report marginal invariance and
specified interaction energies separately. Any energy conclusion must name
the Hamiltonian whose expectation was checked. Remove the inference from
one-site invariance to unrestricted absence of local energy disturbance in
comments, output labels, and README coverage. Keep further physical
interpretations distinguishable from what these diagnostics establish.

Closure evidence: the test reports both the unchanged one-site marginals and
the energy change of 2 on the first step, and rejects a blanket no-energy-change
conclusion. No new spacetime theory or general physics correspondence proof
is required to close this finding.

# Verification and evidence

- `uv run experiments/quantum_testbed.py` completed successfully after allowing
  access to the existing uv environment. Initial sandbox attempts could not
  write the uv cache or fetch NumPy; those were environment restrictions.
- The complete source was inspected and all four experiment outputs read.
  The printed baseline includes one-rogue fidelity 1, the reported mixed
  intermediate Clifford cases, deadlock and perturbed clock traces, the two
  ignition traces, and maximal first-step cut entropy with unchanged one-site
  marginals. Successful execution is not acceptance of unchecked conclusions.
- The D9 channel mutation completed successfully despite fidelity zero.
  The identity-channel mutation also completed successfully despite one-rogue
  fidelity `0.0000466895`.
- The D10 negative control used the exact production transversal factors and
  passed the current matches while losing all logical information upon erasure.
- The D11 probe used the production initial state and operators, not a modified
  evolution. Both energy expectations and single-site deviations were measured.
- Probes ran in memory and left no experimental files or product changes.
- No Lean files changed; prior Lean build and axiom evidence remains applicable.
  Unchanged Python scans were not rerun.
- `nix flake check` passed all seven checks during review and is required on
  the finalized review and worker submission before their commits.

The next review should rerun the advertised quantum task and the discriminating
negative controls above. Existing numerical values alone do not close these
findings. Do not broaden the round into a general assessment of the physics
program or substitute broad terminology objections for the stated tests.

# Handoff

Work from `REVIEW.md` and resolve D9–D11. Preserve the accepted foundation and
perform this round's bounded verification work. Rewrite `REVIEW.md` as
`READY FOR REVIEW`, with the exact finalized candidate (`change / commit`)
and evidence for every drawer. Run the required checks and commit the candidate
and submission under the repository's conventions before handing back.
Merely replying in chat is not a submission.
