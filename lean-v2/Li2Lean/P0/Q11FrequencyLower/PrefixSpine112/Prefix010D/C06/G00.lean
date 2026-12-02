/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 921 512 221059 122880 15415808729 2500000000 65086461167973364121685171389)
    (Row.mk 221059 122880 110539 61440 15415808729 2500000000 32545017022793929214415822222)
    (Row.mk 110539 61440 73699 40960 15415808729 2500000000 21697868971936328184360499854)
    (Row.mk 73699 40960 55279 30720 15416967389 2500000000 16274294944659489963348565989)
    (Row.mk 55279 30720 44227 24576 15416967389 2500000000 13020150526815200283793287894)
    (Row.mk 44227 24576 36859 20480 15416967389 2500000000 10850720913687387678217817675) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
end
