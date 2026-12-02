/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4453 2560 213763 122880 30553386773 5000000000 63713917814142499605752157543)
    (Row.mk 213763 122880 106891 61440 30553386773 5000000000 31858746811717266617986241520)
    (Row.mk 106891 61440 71267 40960 30553386773 5000000000 21240356474948350189820234695)
    (Row.mk 71267 40960 10691 6144 30555398297 5000000000 3186232260918768919017775278)
    (Row.mk 10691 6144 213839 122880 30555398297 5000000000 63728221004026843142090573968)
    (Row.mk 213839 122880 35643 20480 30555398297 5000000000 10621966130300128504580099230) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
end
