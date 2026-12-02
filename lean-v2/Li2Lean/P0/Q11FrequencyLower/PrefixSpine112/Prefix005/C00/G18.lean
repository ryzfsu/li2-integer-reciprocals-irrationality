/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22457 20480 134761 122880 55990218081 10000000000 48756720065319026096620989071)
    (Row.mk 134761 122880 6739 6144 55990218081 10000000000 2438017261321329699052292372)
    (Row.mk 6739 6144 44933 40960 55990218081 10000000000 16254656789982471620384503701)
    (Row.mk 44933 40960 67409 61440 56003738993 10000000000 24383797747942705337061072852)
    (Row.mk 67409 61440 134837 122880 56003738993 10000000000 48771220604244502172052545545)
    (Row.mk 134837 122880 5619 5120 56003738993 10000000000 2032285237292858705100944267) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C00
end
