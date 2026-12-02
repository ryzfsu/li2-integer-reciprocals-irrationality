/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 531 1024 63739 122880 28947840053 10000000000 35035225002613160493779536673)
    (Row.mk 63739 122880 31879 61440 28947840053 10000000000 17519479654273047088757495497)
    (Row.mk 31879 61440 21259 40960 28947840053 10000000000 11680897855694686491726791839)
    (Row.mk 21259 40960 15949 30720 14491182173 5000000000 8761606944560551609642578764)
    (Row.mk 15949 30720 12763 24576 14491182173 5000000000 7010032388407135694201903637)
    (Row.mk 12763 24576 10639 20480 14491182173 5000000000 5842316009746602055183109707) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
end
