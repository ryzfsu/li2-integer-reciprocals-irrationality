/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14629 20480 87793 122880 40735166053 10000000000 39729396066315047070271457909)
    (Row.mk 87793 122880 21953 30720 40735166053 10000000000 9933270149521987442656477294)
    (Row.mk 21953 30720 29277 40960 40735166053 10000000000 13245588365785809366112752886)
    (Row.mk 29277 40960 8785 12288 2547438031 625000000 3974044956413252262879228197)
    (Row.mk 8785 12288 87869 122880 2547438031 625000000 39744133998422270505241592431)
    (Row.mk 87869 122880 1831 2560 2547438031 625000000 828079550004910530009879910) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
end
