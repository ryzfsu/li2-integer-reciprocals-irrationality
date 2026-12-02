/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2409 4096 72289 122880 33622356733 10000000000 36711092482625141846303180303)
    (Row.mk 72289 122880 18077 30720 33622356733 10000000000 9178701724250603788204773480)
    (Row.mk 18077 30720 24109 40960 33622356733 10000000000 12239507090061006917989298996)
    (Row.mk 24109 40960 36173 61440 33651177713 10000000000 18361117801089729753061392446)
    (Row.mk 36173 61440 14473 24576 33651177713 10000000000 7345189978600845413981904077)
    (Row.mk 14473 24576 377 640 33651177713 10000000000 191300334076405280796737785) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
end
