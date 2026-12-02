/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1907 2560 18311 24576 1691088077 400000000 8091662150654431720726723693)
    (Row.mk 18311 24576 45787 61440 1691088077 400000000 20230994510706620653691735655)
    (Row.mk 45787 61440 30531 40960 1691088077 400000000 13488555752925352665218015413)
    (Row.mk 30531 40960 22903 30720 42300082489 10000000000 10117336366342250232326853127)
    (Row.mk 22903 30720 91631 122880 42300082489 10000000000 40473023641200459248244132503)
    (Row.mk 91631 122880 3055 4096 42300082489 10000000000 1349223392875960632429502309) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
end
