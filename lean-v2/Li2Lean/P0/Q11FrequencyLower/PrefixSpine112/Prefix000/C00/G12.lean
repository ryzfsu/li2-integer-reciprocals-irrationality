/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5139 10240 61687 122880 13810497081 5000000000 34631637685061337266781946298)
    (Row.mk 61687 122880 30853 61440 13810497081 5000000000 17317688600140860938706660490)
    (Row.mk 30853 61440 4115 8192 13810497081 5000000000 2309274444428731690011869969)
    (Row.mk 4115 8192 3859 7680 13831212467 5000000000 2165178505220311774551161312)
    (Row.mk 3859 7680 61763 122880 13831212467 5000000000 34646595451579644644309347807)
    (Row.mk 61763 122880 10297 20480 13831212467 5000000000 5775055795101803446482642812) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
end
