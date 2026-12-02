/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27169 20480 163033 122880 30525489491 5000000000 54133435819478965919107342746)
    (Row.mk 163033 122880 40763 30720 30525489491 5000000000 13534259645557276875400339896)
    (Row.mk 40763 30720 54357 40960 30525489491 5000000000 18046880444043090743976358150)
    (Row.mk 54357 40960 16309 12288 6105732943 1000000000 5414424406918202521670249079)
    (Row.mk 16309 12288 163109 122880 6105732943 1000000000 54147846793389930870708273790)
    (Row.mk 163109 122880 6797 5120 6105732943 1000000000 2256310396031481371547665507) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
end
