/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3247 2048 194839 122880 60275038419 10000000000 60148266236977807657645082539)
    (Row.mk 194839 122880 97429 61440 60275038419 10000000000 30075925304245153855052604022)
    (Row.mk 97429 61440 64959 40960 60275038419 10000000000 20051811656878326999443197085)
    (Row.mk 64959 40960 12181 7680 60275151373 10000000000 3759938707713343873042355739)
    (Row.mk 12181 7680 38983 24576 60275151373 10000000000 12032520733365508932819010358)
    (Row.mk 38983 24576 32489 20480 60275151373 10000000000 10027698000146463787372677765) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
end
