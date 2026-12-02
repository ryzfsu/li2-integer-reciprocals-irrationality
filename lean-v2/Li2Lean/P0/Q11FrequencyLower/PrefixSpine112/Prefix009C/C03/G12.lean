/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3361 2048 201679 122880 3776539649 625000000 61438047272947909761884037902)
    (Row.mk 201679 122880 100849 61440 3776539649 625000000 30720814188608488213535160529)
    (Row.mk 100849 61440 67239 40960 3776539649 625000000 20481736490898621634866124000)
    (Row.mk 67239 40960 25217 15360 60426819057 10000000000 7681098819923264001140878207)
    (Row.mk 25217 15360 40351 24576 60426819057 10000000000 12290474327457850838663494605)
    (Row.mk 40351 24576 33629 20480 60426819057 10000000000 10242658784401137924656821271) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
end
