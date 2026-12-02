/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11979 10240 143767 122880 57972216373 10000000000 50473141734924832691359506387)
    (Row.mk 143767 122880 71893 61440 57972216373 10000000000 25238379489785083098874052821)
    (Row.mk 71893 61440 9587 8192 57972216373 10000000000 3365358413890833347693359935)
    (Row.mk 9587 8192 8989 7680 7247968523 1250000000 3155249588831577649642798825)
    (Row.mk 8989 7680 143843 122880 7247968523 1250000000 50487610618401799392868595698)
    (Row.mk 143843 122880 23977 20480 7247968523 1250000000 8415204633275929479747330890) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
end
