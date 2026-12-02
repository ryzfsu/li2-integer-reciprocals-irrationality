/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12007 20480 72061 122880 33506831119 10000000000 36666516292200365124737709835)
    (Row.mk 72061 122880 901 1536 33506831119 10000000000 458377890023932659125104172)
    (Row.mk 901 1536 24033 40960 33506831119 10000000000 12224648690093925358463415980)
    (Row.mk 24033 40960 36059 61440 16767874463 5000000000 18338830448657209291364686241)
    (Row.mk 36059 61440 72137 122880 16767874463 5000000000 36681375683025098444775951296)
    (Row.mk 72137 122880 6013 10240 16767874463 5000000000 3057090868952197385664465600) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C07
end
