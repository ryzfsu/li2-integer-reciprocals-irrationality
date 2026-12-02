/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16529 20480 99193 122880 45220561261 10000000000 41934580753033478756469319210)
    (Row.mk 99193 122880 24803 30720 45220561261 10000000000 10484561823178533618263008356)
    (Row.mk 24803 30720 33077 40960 45220561261 10000000000 13980637934917903485837222851)
    (Row.mk 33077 40960 9925 12288 5655203227 1250000000 4194558028915945512679175488)
    (Row.mk 9925 12288 99269 122880 5655203227 1250000000 41949246745938614309085708250)
    (Row.mk 99269 122880 4137 5120 5655203227 1250000000 1748038048962434635208990548) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
end
