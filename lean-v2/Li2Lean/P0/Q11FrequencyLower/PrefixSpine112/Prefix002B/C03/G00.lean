/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 797 1024 95659 122880 10972220533 2500000000 41252115631172536250634296357)
    (Row.mk 95659 122880 47839 61440 10972220533 2500000000 20627893720517287653423567333)
    (Row.mk 47839 61440 31899 40960 10972220533 2500000000 13753153073953662870321009276)
    (Row.mk 31899 40960 23929 30720 43910766613 10000000000 10315782743414881832147960399)
    (Row.mk 23929 30720 19147 24576 43910766613 10000000000 8253360539287587961081560480)
    (Row.mk 19147 24576 15959 20480 43910766613 10000000000 6878412398367328594743068147) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
end
