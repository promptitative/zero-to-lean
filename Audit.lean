import ZeroToLean
/-! Prints every axiom the whole ledger rests on. `tools/audit.sh` fails if anything other
than Lean's three standard axioms appears (in particular `sorryAx`). -/
#print axioms ZeroToLean.allClaims
