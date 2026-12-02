/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6493 5120 155851 122880 60108815917 10000000000 52770647155438186598449341345)
    (Row.mk 155851 122880 15587 12288 60108815917 10000000000 5277425496570866747149585875)
    (Row.mk 15587 12288 51963 40960 60108815917 10000000000 17592620920702591267856991937)
    (Row.mk 51963 40960 38977 30720 60117334453 10000000000 13195367636159587516054232455)
    (Row.mk 38977 30720 155927 122880 60117334453 10000000000 52785078313303239934381932909)
    (Row.mk 155927 122880 25991 20480 60117334453 10000000000 8798114344684214384449519980) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
end
