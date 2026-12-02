/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8483 10240 20363 24576 46176180409 10000000000 8488061001410987902833806807)
    (Row.mk 20363 24576 50917 61440 46176180409 10000000000 21221983899846652710160170236)
    (Row.mk 50917 61440 33951 40960 46176180409 10000000000 14149210188555632523849312435)
    (Row.mk 33951 40960 6367 7680 23098326921 5000000000 2653205831561413625422376134)
    (Row.mk 6367 7680 101891 122880 23098326921 5000000000 42454956017647366332778613437)
    (Row.mk 101891 122880 3397 4096 23098326921 5000000000 1415287290122267990848397793) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
end
