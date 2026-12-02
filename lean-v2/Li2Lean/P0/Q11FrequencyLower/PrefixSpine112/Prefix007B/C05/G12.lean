/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2829 2048 169759 122880 61657243731 10000000000 55408029324021331023674632813)
    (Row.mk 169759 122880 84889 61440 61657243731 10000000000 27705813846612961422579501586)
    (Row.mk 84889 61440 56599 40960 61657243731 10000000000 18471742016815676817269143401)
    (Row.mk 56599 40960 21227 15360 30830512559 5000000000 6927353049460873514364107007)
    (Row.mk 21227 15360 33967 24576 30830512559 5000000000 11084484545789625898355852244)
    (Row.mk 33967 24576 28309 20480 30830512559 5000000000 9237670175038797937654335707) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C05
end
