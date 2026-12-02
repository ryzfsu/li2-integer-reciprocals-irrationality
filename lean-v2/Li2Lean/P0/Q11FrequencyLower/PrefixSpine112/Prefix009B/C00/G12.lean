/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16387 10240 196663 122880 12057930053 2000000000 60492323422800001237148668491)
    (Row.mk 196663 122880 98341 61440 12057930053 2000000000 30247953451289686316059963069)
    (Row.mk 98341 61440 65567 40960 12057930053 2000000000 20166496791049947312726559354)
    (Row.mk 65567 40960 2459 1536 60290450267 10000000000 756288422931413067842267717)
    (Row.mk 2459 1536 196739 122880 60290450267 10000000000 60506657286670618979947008069)
    (Row.mk 196739 122880 32793 20480 60290450267 10000000000 10085040121604033014064199448) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C00
end
