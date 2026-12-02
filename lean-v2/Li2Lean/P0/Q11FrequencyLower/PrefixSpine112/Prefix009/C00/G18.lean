/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6437 4096 193129 122880 3014170557 500000000 59825634228140589208601848709)
    (Row.mk 193129 122880 48287 30720 3014170557 500000000 14957304862416344391558452481)
    (Row.mk 48287 30720 64389 40960 3014170557 500000000 19944268220556657152124587670)
    (Row.mk 64389 40960 96593 61440 60282739409 10000000000 29918194932078041070563339167)
    (Row.mk 96593 61440 38641 24576 60282739409 10000000000 11967995011425084093589250899)
    (Row.mk 38641 24576 8051 5120 60282739409 10000000000 2493481676690820702906743633) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C00
end
