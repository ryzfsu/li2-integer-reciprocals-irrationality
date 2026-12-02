/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7077 10240 84943 122880 39523574427 10000000000 39176342935145798404394583529)
    (Row.mk 84943 122880 42481 61440 39523574427 10000000000 19590016223411722134499982448)
    (Row.mk 42481 61440 28327 40960 39523574427 10000000000 13061240641533911087461619795)
    (Row.mk 28327 40960 2125 3072 39548186973 10000000000 979685284212256005344357247)
    (Row.mk 2125 3072 85019 122880 39548186973 10000000000 39191100778498536258968526094)
    (Row.mk 85019 122880 14173 20480 39548186973 10000000000 6532465025772698140360693002) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
end
