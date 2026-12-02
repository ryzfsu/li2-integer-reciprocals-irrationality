/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2753 2048 165199 122880 765982279 125000000 54544068618527951998397951952)
    (Row.mk 165199 122880 82609 61440 765982279 125000000 27273834966368893528828652658)
    (Row.mk 82609 61440 55079 40960 765982279 125000000 18183757078128555842537681005)
    (Row.mk 55079 40960 20657 15360 2451367263 400000000 6819359065434260143131526215)
    (Row.mk 20657 15360 33055 24576 2451367263 400000000 10911694760001102996249231416)
    (Row.mk 33055 24576 27549 20480 2451367263 400000000 9093679177330409240362649985) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
end
