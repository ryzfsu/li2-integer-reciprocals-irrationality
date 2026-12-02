/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3377 5120 81067 122880 37811752689 10000000000 38422959689437493649904058195)
    (Row.mk 81067 122880 40543 61440 37811752689 10000000000 19213328161117756044017356272)
    (Row.mk 40543 61440 5407 8192 37811752689 10000000000 2562023527940065335258527703)
    (Row.mk 5407 8192 20281 30720 37837487747 10000000000 9608512370011066369640915860)
    (Row.mk 20281 30720 81143 122880 37837487747 10000000000 38437746005075732354121081830)
    (Row.mk 81143 122880 13527 20480 37837487747 10000000000 6406907082367623414256885919) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
end
