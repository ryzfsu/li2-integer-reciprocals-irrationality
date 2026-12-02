/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1519 1024 182299 122880 12318431073 2000000000 57780453682694251002859333482)
    (Row.mk 182299 122880 91159 61440 12318431073 2000000000 28892022311333618551634837366)
    (Row.mk 91159 61440 60779 40960 12318431073 2000000000 19262545184024324101854323535)
    (Row.mk 60779 40960 45589 30720 61584471759 10000000000 14447806617728356609347883543)
    (Row.mk 45589 30720 36475 24576 61584471759 10000000000 11558963475838113766210776993)
    (Row.mk 36475 24576 30399 20480 61584471759 10000000000 9633068046151061387275371000) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
end
