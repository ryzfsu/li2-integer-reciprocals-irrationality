/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27321 20480 32789 24576 61150279359 10000000000 10861270796188748901396100863)
    (Row.mk 32789 24576 40991 30720 61150279359 10000000000 13577489032444129357414461511)
    (Row.mk 40991 30720 54661 40960 61150279359 10000000000 18104519421960554101758447890)
    (Row.mk 54661 40960 82001 61440 61156320531 10000000000 27158580194630855648800914453)
    (Row.mk 82001 61440 164021 122880 61156320531 10000000000 54320762499919195889809761105)
    (Row.mk 164021 122880 1367 1024 61156320531 10000000000 452703038315472057372556669) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
end
