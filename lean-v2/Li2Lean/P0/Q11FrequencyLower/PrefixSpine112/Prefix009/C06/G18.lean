/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 32641 20480 39173 24576 60280558349 10000000000 12068361786939697082582427445)
    (Row.mk 39173 24576 48971 30720 60280558349 10000000000 15086348200683626335494171171)
    (Row.mk 48971 30720 65301 40960 60280558349 10000000000 20116325553830848118617905743)
    (Row.mk 65301 40960 97961 61440 60281073731 10000000000 30176280255487127645559713954)
    (Row.mk 97961 61440 195941 122880 60281073731 10000000000 60356144351181290587501408178)
    (Row.mk 195941 122880 1633 1024 60281073731 10000000000 502997734850960852399991677) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
end
