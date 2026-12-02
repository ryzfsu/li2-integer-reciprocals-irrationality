/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13717 20480 82321 122880 38373974189 10000000000 38666860850297078366254609620)
    (Row.mk 82321 122880 4117 6144 38373974189 10000000000 1933527756680024766487777015)
    (Row.mk 4117 6144 27453 40960 38373974189 10000000000 12891416460548990855399399501)
    (Row.mk 27453 40960 41189 61440 38399335091 10000000000 19338971797223306284132507937)
    (Row.mk 41189 61440 82397 122880 38399335091 10000000000 38681637772009513872995106405)
    (Row.mk 82397 122880 1717 2560 38399335091 10000000000 805944414882203563828436695) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C05
end
