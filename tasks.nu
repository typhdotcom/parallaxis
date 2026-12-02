def main [] {
    print "usage: nu tasks.nu <task>"
    print ""
    print "tasks:"
    print "  build        compile the Lean library"
    print "  axioms       audit axioms of all headline theorems"
    print "  cache        fetch prebuilt mathlib artifacts"
    print "  experiments  run the Python single-clock and two-clock scans"
    print "  check        evaluate the flake and run its checks"
    print "  fmt          rewrite the tree with the flake's formatters"
}

# Compile the Lean library
def "main build" [] {
    lake build
}

# Audit axioms of all headline theorems
def "main axioms" [] {
    lake env lean scripts/Axioms.lean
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
}

# Evaluate the flake and run its checks
def "main check" [] {
    nix flake check
}

# Rewrite the tree with the flake's formatters
def "main fmt" [] {
    nix fmt
}
