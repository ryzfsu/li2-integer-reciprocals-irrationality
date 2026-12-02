/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23749 20480 142513 122880 7214402523 1250000000 50234368365711560668096780841)
    (Row.mk 142513 122880 35633 30720 7214402523 1250000000 12559496666059795713973571254)
    (Row.mk 35633 30720 47517 40960 7214402523 1250000000 16747201648895563323412657191)
    (Row.mk 47517 40960 14257 12288 3607939879 625000000 5024522321305755591736629787)
    (Row.mk 14257 12288 142589 122880 3607939879 625000000 50248841463355253587503065650)
    (Row.mk 142589 122880 2971 2560 3607939879 625000000 1046926243699651142817381343) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
end
