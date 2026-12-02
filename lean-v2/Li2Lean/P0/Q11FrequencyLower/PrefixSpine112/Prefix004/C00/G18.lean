/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4005 4096 120169 122880 13033703519 2500000000 45967087380919078191862493319)
    (Row.mk 120169 122880 30047 30720 13033703519 2500000000 11492681825939107516792217972)
    (Row.mk 30047 30720 40069 40960 13033703519 2500000000 15324789068535733397168127117)
    (Row.mk 40069 40960 60113 61440 52151387331 10000000000 22989003543238186422783689992)
    (Row.mk 60113 61440 24049 24576 52151387331 10000000000 9196329389273786140623699411)
    (Row.mk 24049 24576 5011 5120 52151387331 10000000000 1916053616053743951318305643) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C00
end
