/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4251 5120 102043 122880 23128998969 5000000000 42484256760357508108274097551)
    (Row.mk 102043 122880 51031 61440 23128998969 5000000000 21243959616736794503094677961)
    (Row.mk 51031 61440 34027 40960 23128998969 5000000000 14163860560002520112971864510)
    (Row.mk 34027 40960 5105 6144 46278420579 10000000000 2124762204998314751619201354)
    (Row.mk 5105 6144 102119 122880 46278420579 10000000000 42498906493356663593516353778)
    (Row.mk 102119 122880 17023 20480 46278420579 10000000000 7083761476697589018551654532) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
end
