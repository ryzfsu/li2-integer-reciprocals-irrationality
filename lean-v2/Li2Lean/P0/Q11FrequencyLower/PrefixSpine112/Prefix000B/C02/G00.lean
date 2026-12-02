/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 275 512 66019 122880 30280165417 10000000000 35483007515321683433975046191)
    (Row.mk 66019 122880 33019 61440 30280165417 10000000000 17743368120096454224603631269)
    (Row.mk 33019 61440 22019 40960 30280165417 10000000000 11830154973146910767856941800)
    (Row.mk 22019 40960 16519 30720 30312416091 10000000000 8873548388269883316689186466)
    (Row.mk 16519 30720 13219 24576 30312416091 10000000000 7099584428224736678311045510)
    (Row.mk 13219 24576 11019 20480 30312416091 10000000000 5916941780597924752884164879) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C02
end
