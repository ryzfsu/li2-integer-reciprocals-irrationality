/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17213 20480 103297 122880 9340874803 2000000000 42725923280165136509217112690)
    (Row.mk 103297 122880 25829 30720 9340874803 2000000000 10682396003373623794722311363)
    (Row.mk 25829 30720 6889 8192 9340874803 2000000000 2848882981379347856788218486)
    (Row.mk 6889 8192 51677 61440 46724518819 10000000000 21368452700879510050041757693)
    (Row.mk 51677 61440 103373 122880 46724518819 10000000000 42740566056707615147088045724)
    (Row.mk 103373 122880 1077 1280 46724518819 10000000000 445252361307736602798494478) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
end
