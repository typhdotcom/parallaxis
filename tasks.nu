def main [] {
    print "usage: nu tasks.nu <task>"
    print ""
    print "tasks:"
    print "  build        compile the Lean library"
    print "  axioms       audit axioms of all headline theorems under --trust=0"
    print "  cache        fetch prebuilt mathlib artifacts"
    print "  experiments  run the Python clock and Heyting frame scans"
    print "  quantum      run the quantum-physics falsification testbed (uv)"
    print "  radial       run the multi-layer radial HaPPY QEC simulation (uv)"
    print "  check        evaluate the flake, run its checks, and audit axioms"
    print "  fmt          rewrite the tree with the flake's formatters"
}

# Compile the Lean library
def "main build" [] {
    lake build
}

# Audit axioms of all headline theorems under --trust=0
def "main axioms" [] {
    math-docs axioms
    math-docs axioms --audit-file scripts/Axioms.lean --no-require-theorems
}

# Fetch prebuilt mathlib artifacts (run after changing lean-toolchain or the mathlib rev)
def "main cache" [] {
    lake exe cache get
}

# Run the Python exploratory scans
def "main experiments" [] {
    python3 experiments/single_clock.py
    python3 experiments/two_clock.py
    python3 experiments/heyting_parallax.py
    python3 -B experiments/fork_scan.py
    python3 -B experiments/cycles.py
}

# Run the quantum-physics falsification testbed
def "main quantum" [] {
    uv run experiments/quantum_testbed.py
}

# Run the multi-layer radial HaPPY QEC simulation
def "main radial" [] {
    uv run experiments/radial_happy.py
}

# Evaluate the flake, build the Lean targets, and audit axioms
def "main check" [] {
    nix flake check
    lake build Parallaxis comparator.Solution --wfail
    main axioms
}

# Rewrite the tree with the flake's formatters
def "main fmt" [] {
    nix fmt
}
