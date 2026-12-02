/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15693 20480 94177 122880 21657565541 5000000000 40965624361607144643245179468)
    (Row.mk 94177 122880 23549 30720 21657565541 5000000000 10242324615090804417195905100)
    (Row.mk 23549 30720 6281 8192 21657565541 5000000000 2731531501964685134197972891)
    (Row.mk 6281 8192 47117 61440 10834342179 2500000000 20488323284468148945515004837)
    (Row.mk 47117 61440 94253 122880 10834342179 2500000000 40980320578769252593830364727)
    (Row.mk 94253 122880 491 640 10834342179 2500000000 213458304994672450464808182) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
end
