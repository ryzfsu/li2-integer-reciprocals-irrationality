/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24167 20480 145021 122880 11644576071 2000000000 50711846032055663416086873049)
    (Row.mk 145021 122880 1813 1536 11644576071 2000000000 633943277970841637200315500)
    (Row.mk 1813 1536 48353 40960 11644576071 2000000000 16906359475882931266375025357)
    (Row.mk 48353 40960 72539 61440 58234122353 10000000000 25361347301001697436791278271)
    (Row.mk 72539 61440 145097 122880 58234122353 10000000000 50726310760734476219890649054)
    (Row.mk 145097 122880 12093 10240 58234122353 10000000000 4227493908653781574266192520) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
end
