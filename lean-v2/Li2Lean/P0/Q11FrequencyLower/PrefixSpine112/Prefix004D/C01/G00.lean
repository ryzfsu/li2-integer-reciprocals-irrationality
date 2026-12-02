/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5467 5120 131227 122880 13782060631 2500000000 48082129911997810922900225950)
    (Row.mk 131227 122880 65623 61440 13782060631 2500000000 24042879206881049817035712343)
    (Row.mk 65623 61440 8751 8192 13782060631 2500000000 3205959126479269654694080773)
    (Row.mk 8751 8192 32821 30720 55142513151 10000000000 12023253840570699246420579056)
    (Row.mk 32821 30720 131303 122880 55142513151 10000000000 48096643809047505360205137194)
    (Row.mk 131303 122880 21887 20480 55142513151 10000000000 8016712039581219650225644753) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C01
end
