/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18363 10240 44075 24576 7700990591 1250000000 12991566527915296212600325471)
    (Row.mk 44075 24576 110197 61440 7700990591 1250000000 32480702892082636480599842014)
    (Row.mk 110197 61440 73471 40960 7700990591 1250000000 21654992973772230484524734254)
    (Row.mk 73471 40960 13777 7680 6161251209 1000000000 4060534503189497728811776131)
    (Row.mk 13777 7680 220451 122880 6161251209 1000000000 64972125173312316431810935528)
    (Row.mk 220451 122880 7349 4096 6161251209 1000000000 2165856609605299211399735340) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
end
