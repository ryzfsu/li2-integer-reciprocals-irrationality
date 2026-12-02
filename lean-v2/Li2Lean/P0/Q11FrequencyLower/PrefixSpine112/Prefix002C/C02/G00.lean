/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2059 2560 98851 122880 9018780129 2000000000 41868578303878321567194001357)
    (Row.mk 98851 122880 9887 12288 9018780129 2000000000 4187224534234085000776526621)
    (Row.mk 9887 12288 32963 40960 9018780129 2000000000 13958637451010461062342110266)
    (Row.mk 32963 40960 24727 30720 9023008661 2000000000 10469894833989304080443184885)
    (Row.mk 24727 30720 98927 122880 9023008661 2000000000 41883246291125642018716238301)
    (Row.mk 98927 122880 16491 20480 9023008661 2000000000 6981152203090658379279267296) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
end
