/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11257 10240 135103 122880 5607116049 1000000000 48821970277679634646831697183)
    (Row.mk 135103 122880 67561 61440 5607116049 1000000000 24412797561412423603856743520)
    (Row.mk 67561 61440 45047 40960 5607116049 1000000000 16276406650151242228964792992)
    (Row.mk 45047 40960 3379 3072 56084608159 10000000000 1220821119014254343988248707)
    (Row.mk 3379 3072 135179 122880 56084608159 10000000000 48836469553178087923847542616)
    (Row.mk 135179 122880 22533 20480 56084608159 10000000000 8140015721380227916932834702) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C01
end
