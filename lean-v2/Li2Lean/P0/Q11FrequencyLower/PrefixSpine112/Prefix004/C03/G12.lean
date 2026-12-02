/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10117 10240 121423 122880 52496701733 10000000000 46207277498894835745469388180)
    (Row.mk 121423 122880 60721 61440 52496701733 10000000000 23105458023618006249999188279)
    (Row.mk 60721 61440 40487 40960 52496701733 10000000000 15404851524972051018308675107)
    (Row.mk 40487 40960 3037 3072 52513015591 10000000000 1155454827048503425776328303)
    (Row.mk 3037 3072 121499 122880 52513015591 10000000000 46221831568312842485019841514)
    (Row.mk 121499 122880 20253 20480 52513015591 10000000000 7704245005673190984990505400) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C03
end
