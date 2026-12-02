/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33173 20480 199057 122880 15084720209 2500000000 60943769883610239339552361867)
    (Row.mk 199057 122880 49769 30720 15084720209 2500000000 15236838053956806109543786863)
    (Row.mk 49769 30720 13273 8192 15084720209 2500000000 4063395635935895346521472923)
    (Row.mk 13273 8192 99557 61440 60340415901 10000000000 30477258426622722219542994574)
    (Row.mk 99557 61440 199133 122880 60340415901 10000000000 60958099158449854605324366755)
    (Row.mk 199133 122880 4149 2560 60340415901 10000000000 1270035030305275995057764332) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C05
end
