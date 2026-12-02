/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5221 4096 156649 122880 60226636249 10000000000 52922163276111381477952536756)
    (Row.mk 156649 122880 39167 30720 60226636249 10000000000 13231442626556049436300223963)
    (Row.mk 39167 30720 52229 40960 60226636249 10000000000 17643125907528143792992919391)
    (Row.mk 52229 40960 78353 61440 15058733169 2500000000 26466492462597446982490594301)
    (Row.mk 78353 61440 31345 24576 15058733169 2500000000 10587318422811679262367990355)
    (Row.mk 31345 24576 6531 5120 15058733169 2500000000 2205841637049072852141481110) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C00
end
