module
public import Li2Lean.P0.SeedLiteral.Factors
@[expose] public section
namespace Li2Lean.P0.SeedLiteral

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000 in
theorem p0_row59 (j : Fin 64) :
    aMat (59 : Fin 64) j = (lMat * uMat) (59 : Fin 64) j := by
  fin_cases j <;> decide +kernel
end Li2Lean.P0.SeedLiteral


end
