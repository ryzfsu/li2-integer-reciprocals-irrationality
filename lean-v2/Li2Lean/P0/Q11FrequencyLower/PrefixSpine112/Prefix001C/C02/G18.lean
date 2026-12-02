/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14097 20480 84601 122880 39375566021 10000000000 39109925917220689331690338162)
    (Row.mk 84601 122880 4231 6144 39375566021 10000000000 1955680802036413805406252498)
    (Row.mk 4231 6144 28213 40960 39375566021 10000000000 13039102043387841809676676793)
    (Row.mk 28213 40960 42329 61440 19700136913 5000000000 19560498092768039458968882514)
    (Row.mk 42329 61440 84677 122880 19700136913 5000000000 39124686206855574471987720909)
    (Row.mk 84677 122880 3529 5120 19700136913 5000000000 1630349008088818594323639543) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
end
