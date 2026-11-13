module
public import Li2Lean.P0.SeedLiteral.ActualSourceBlock8
@[expose] public section

namespace Li2Lean.P0.SeedLiteral

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

@[simp] theorem actualSeed_row42 (c : Fin 64) :
    actualSeedEntry (42 : Fin 64) c = (((aTable[42]!)[c.val]! : Nat) : F83) := by
  fin_cases c
  all_goals rw [actualSeedEntry_bottom_formula _ _ (by decide)]
  all_goals apply ZMod.val_injective 83
  all_goals decide +kernel

#print axioms actualSeed_row42

end Li2Lean.P0.SeedLiteral


end
