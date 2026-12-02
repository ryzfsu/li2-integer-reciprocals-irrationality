/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36631 20480 43961 24576 15390568617 2500000000 12970126967487279833242051010)
    (Row.mk 43961 24576 13739 7680 15390568617 2500000000 4053388012857397446529453701)
    (Row.mk 13739 7680 73281 40960 15390568617 2500000000 21619260522175335000452138492)
    (Row.mk 73281 40960 109931 61440 30783410509 5000000000 32430677459930286034094757773)
    (Row.mk 109931 61440 219881 122880 30783410509 5000000000 64864928265723295401497771827)
    (Row.mk 219881 122880 3665 2048 30783410509 5000000000 1081141693401923496384815457) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
end
