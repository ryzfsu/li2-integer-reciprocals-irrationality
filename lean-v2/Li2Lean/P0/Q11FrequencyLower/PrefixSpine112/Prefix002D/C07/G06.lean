/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17479 20480 104893 122880 11815923577 2500000000 43033334413363118364074839284)
    (Row.mk 104893 122880 6557 7680 11815923577 2500000000 2689812060915984459522668446)
    (Row.mk 6557 7680 34977 40960 11815923577 2500000000 14346883836790255888512598188)
    (Row.mk 34977 40960 10495 12288 47283489083 10000000000 4304431002051468918470820777)
    (Row.mk 10495 12288 104969 122880 47283489083 10000000000 43047968505094035528309632714)
    (Row.mk 104969 122880 8749 10240 47283489083 10000000000 3587635580342943671092126608) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C07
end
