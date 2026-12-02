/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7153 10240 17171 24576 39915487679 10000000000 7870680284417786730287541381)
    (Row.mk 17171 24576 42937 61440 39915487679 10000000000 19678544658667164029984148871)
    (Row.mk 42937 61440 28631 40960 39915487679 10000000000 13120259059711940833873916713)
    (Row.mk 28631 40960 10739 15360 312030073 78125000 4920558125937852069567373402)
    (Row.mk 10739 15360 85931 122880 312030073 78125000 39368152802444706197620838403)
    (Row.mk 85931 122880 2865 4096 312030073 78125000 1312394685465696126409906971) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
end
