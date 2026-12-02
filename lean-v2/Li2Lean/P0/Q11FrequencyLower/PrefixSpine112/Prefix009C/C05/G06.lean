/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33743 20480 202477 122880 60456354291 10000000000 61588446101507495398442252687)
    (Row.mk 202477 122880 791 480 60456354291 10000000000 240593854835578640189359884)
    (Row.mk 791 480 13501 8192 60456354291 10000000000 4106373837705521730548907920)
    (Row.mk 13501 8192 101267 61440 60458711667 10000000000 30799594142266549655364875663)
    (Row.mk 101267 61440 202553 122880 60458711667 10000000000 61602768994760473291470690950)
    (Row.mk 202553 122880 16881 10240 60458711667 10000000000 5133862474688872407379981702) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
end
