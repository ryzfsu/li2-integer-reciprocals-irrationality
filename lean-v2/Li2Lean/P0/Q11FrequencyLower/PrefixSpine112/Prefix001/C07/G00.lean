/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3301 5120 79243 122880 9244739489 2500000000 38067914046390491107749083701)
    (Row.mk 79243 122880 39631 61440 9244739489 2500000000 19035807088808296210911772578)
    (Row.mk 39631 61440 26427 40960 9244739489 2500000000 12691771423965152388976133903)
    (Row.mk 26427 40960 3965 6144 9251314897 2500000000 1903950716461892785262396534)
    (Row.mk 3965 6144 79319 122880 9251314897 2500000000 38082714349654554105744750372)
    (Row.mk 79319 122880 13223 20480 9251314897 2500000000 6347735722192719024391604312) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C07
end
