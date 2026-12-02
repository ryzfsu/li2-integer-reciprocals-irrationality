/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3313 2560 159043 122880 60561054169 10000000000 53376566876197284519124259329)
    (Row.mk 159043 122880 79531 61440 60561054169 10000000000 26690086197687843531252960378)
    (Row.mk 79531 61440 53027 40960 60561054169 10000000000 17794592633716578266497309341)
    (Row.mk 53027 40960 7955 6144 60568659359 10000000000 2669369169676107175548958992)
    (Row.mk 7955 6144 159119 122880 60568659359 10000000000 53390988872495628234184889358)
    (Row.mk 159119 122880 26523 20480 60568659359 10000000000 8899099056345483877150747372) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
end
