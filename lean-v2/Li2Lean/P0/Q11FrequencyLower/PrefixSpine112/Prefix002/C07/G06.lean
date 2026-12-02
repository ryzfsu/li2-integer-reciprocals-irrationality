/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3131 4096 93949 122880 10806510837 2500000000 40921532861004225108338396874)
    (Row.mk 93949 122880 5873 7680 10806510837 2500000000 2557825457260724714793711353)
    (Row.mk 5873 7680 31329 40960 10806510837 2500000000 13642960580531340300537856991)
    (Row.mk 31329 40960 47003 61440 21624167939 5000000000 20466278068639755958834219989)
    (Row.mk 47003 61440 18805 24576 21624167939 5000000000 8187246100647215191721514145)
    (Row.mk 18805 24576 7837 10240 21624167939 5000000000 3411658736622643129892377071) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C07
end
