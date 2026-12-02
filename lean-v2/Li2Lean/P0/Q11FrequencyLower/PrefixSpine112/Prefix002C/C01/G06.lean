/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3283 4096 98509 122880 11241692627 2500000000 41802566854209420027921899942)
    (Row.mk 98509 122880 3079 3840 11241692627 2500000000 1306444824806822746384104555)
    (Row.mk 3079 3840 32849 40960 11241692627 2500000000 13936633968507826297056548482)
    (Row.mk 32849 40960 49283 61440 44987991539 10000000000 20906784694666107725626112502)
    (Row.mk 49283 61440 19717 24576 44987991539 10000000000 8363447369050375467120344734)
    (Row.mk 19717 24576 8217 10240 44987991539 10000000000 3485075356107483473737571006) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C01
end
