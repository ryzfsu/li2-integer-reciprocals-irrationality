/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5335 4096 160069 122880 60695332437 10000000000 53571245797327146647280516918)
    (Row.mk 160069 122880 20011 15360 60695332437 10000000000 6696856324567288387100477359)
    (Row.mk 20011 15360 53369 40960 60695332437 10000000000 17859485127496902355166067374)
    (Row.mk 53369 40960 80063 61440 60702628489 10000000000 26791030077593511270967302273)
    (Row.mk 80063 61440 32029 24576 60702628489 10000000000 10717132982925985756955346135)
    (Row.mk 32029 24576 13347 10240 60702628489 10000000000 4465772471735175026919430071) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C00
end
