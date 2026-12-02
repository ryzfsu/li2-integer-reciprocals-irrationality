/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9889 10240 118687 122880 6462471117 1250000000 45683108327747130358433030753)
    (Row.mk 118687 122880 59353 61440 6462471117 1250000000 22843374951513779305539256541)
    (Row.mk 59353 61440 7915 8192 6462471117 1250000000 3046026097128508371405010660)
    (Row.mk 7915 8192 14843 15360 12929162241 2500000000 5711754123681555364637638522)
    (Row.mk 14843 15360 118763 122880 12929162241 2500000000 45697674500607120668487494815)
    (Row.mk 118763 122880 19797 20480 12929162241 2500000000 7616885998399461197650574567) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
end
