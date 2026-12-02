/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12891 10240 154711 122880 1498379219 250000000 52554153046544226888679408367)
    (Row.mk 154711 122880 15473 12288 1498379219 250000000 5255776169433254998262686338)
    (Row.mk 15473 12288 51583 40960 1498379219 250000000 17520456776025792230323940063)
    (Row.mk 51583 40960 9673 7680 5994399819 1000000000 3285311184236349956888658847)
    (Row.mk 9673 7680 154787 122880 5994399819 1000000000 52568587553448109331441821647)
    (Row.mk 154787 122880 25801 20480 5994399819 1000000000 8762032690846632906761855976) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
end
