/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22229 20480 133393 122880 13915516513 2500000000 48495661991918505165310783318)
    (Row.mk 133393 122880 33353 30720 13915516513 2500000000 12124822107414021531592798142)
    (Row.mk 33353 30720 44477 40960 13915516513 2500000000 16167638283173798832811501432)
    (Row.mk 44477 40960 13345 12288 217483901 39062500 4850654125151844475265305706)
    (Row.mk 13345 12288 133469 122880 217483901 39062500 48510167635651238141810305416)
    (Row.mk 133469 122880 2781 2560 217483901 39062500 1010704041706745472933144631) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
end
