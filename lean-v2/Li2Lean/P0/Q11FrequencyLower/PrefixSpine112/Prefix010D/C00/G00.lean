/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1137 640 218323 122880 122891123 20000000 64571888981127587370084960435)
    (Row.mk 218323 122880 109171 61440 122891123 20000000 32287731468117405460523619274)
    (Row.mk 109171 61440 72787 40960 122891123 20000000 21526345627923503826628149996)
    (Row.mk 72787 40960 10919 6144 30724997817 5000000000 3229130541186797302589971111)
    (Row.mk 10919 6144 218399 122880 30724997817 5000000000 64586184756132371361102243692)
    (Row.mk 218399 122880 36403 20480 30724997817 5000000000 10764959780160173975214908285) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
end
