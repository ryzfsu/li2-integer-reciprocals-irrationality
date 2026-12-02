/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35719 20480 214333 122880 61147263753 10000000000 63821188669822393854063572260)
    (Row.mk 214333 122880 13397 7680 61147263753 10000000000 3989047765202804176431033207)
    (Row.mk 13397 7680 71457 40960 61147263753 10000000000 21276113269608498753607173444)
    (Row.mk 71457 40960 21439 12288 61151344191 10000000000 6383191536656559995811586895)
    (Row.mk 21439 12288 214409 122880 61151344191 10000000000 63835490916466495406918945828)
    (Row.mk 214409 122880 17869 10240 61151344191 10000000000 5319922204877458316776439042) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
end
