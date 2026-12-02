/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15741 10240 188911 122880 12086675899 2000000000 59029476189755055659472657240)
    (Row.mk 188911 122880 18893 12288 12086675899 2000000000 5903306356790167602444993746)
    (Row.mk 18893 12288 62983 40960 12086675899 2000000000 19678883645379232761130509714)
    (Row.mk 62983 40960 23621 15360 60429681681 10000000000 7380029786808116122762210497)
    (Row.mk 23621 15360 188987 122880 60429681681 10000000000 59043825642885174222334134427)
    (Row.mk 188987 122880 31501 20480 60429681681 10000000000 9841235496900039943661668042) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C07
end
