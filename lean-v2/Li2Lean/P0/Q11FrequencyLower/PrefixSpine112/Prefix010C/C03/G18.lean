/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36061 20480 43277 24576 61297583559 10000000000 12841461111344805253853958718)
    (Row.mk 43277 24576 54101 30720 61297583559 10000000000 16052720072695294081055467696)
    (Row.mk 54101 30720 72141 40960 61297583559 10000000000 21404818339045699592144249337)
    (Row.mk 72141 40960 108221 61440 30650927917 5000000000 32109014867896539851551067076)
    (Row.mk 108221 61440 216461 122880 30650927917 5000000000 64221604446750404892316068299)
    (Row.mk 216461 122880 451 256 30650927917 5000000000 133802456562521583006518583) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
end
