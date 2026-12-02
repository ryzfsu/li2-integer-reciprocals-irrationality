/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7837 10240 94063 122880 43270614657 10000000000 40943579145994438314159926719)
    (Row.mk 94063 122880 47041 61440 43270614657 10000000000 20473626711406118442218878690)
    (Row.mk 47041 61440 31367 40960 43270614657 10000000000 13650309223311036331226953406)
    (Row.mk 31367 40960 2353 3072 43292879729 10000000000 1023865047184126185801641461)
    (Row.mk 2353 3072 94139 122880 43292879729 10000000000 40958276075116042057180085205)
    (Row.mk 94139 122880 15693 20480 43292879729 10000000000 6826991705532346632566121133) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
end
