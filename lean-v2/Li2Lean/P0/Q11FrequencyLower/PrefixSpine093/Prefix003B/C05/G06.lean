/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 18543 20480 111277 122880 49404364203 10000000000 44261211217843567627499735263)
    (Row.mk 111277 122880 1739 1920 49404364203 10000000000 691638461538039952752387800)
    (Row.mk 1739 1920 7421 8192 49404364203 10000000000 2951234122367862332246451493)
    (Row.mk 7421 8192 55667 61440 49422790999 10000000000 22136081054549758174550023386)
    (Row.mk 55667 61440 111353 122880 49422790999 10000000000 44275812359185113816352965488)
    (Row.mk 111353 122880 9281 10240 49422790999 10000000000 3689955215481711514608698758) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
end
