/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22951 20480 27545 24576 5667704001 1000000000 9864406996110595178737192134)
    (Row.mk 27545 24576 8609 7680 5667704001 1000000000 3082853590301211733888848286)
    (Row.mk 8609 7680 45921 40960 5667704001 1000000000 16443093297365608111873525505)
    (Row.mk 45921 40960 68891 61440 2267596843 400000000 24666451161194514052629058299)
    (Row.mk 68891 61440 137801 122880 2267596843 400000000 49336524735699740365843561177)
    (Row.mk 137801 122880 2297 2048 2267596843 400000000 822335785533878355264054914) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
end
