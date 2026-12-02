/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2221 2048 133279 122880 27817202267 5000000000 48473902989950709012425941358)
    (Row.mk 133279 122880 66649 61440 27817202267 5000000000 24238764767503079844808346620)
    (Row.mk 66649 61440 44439 40960 27817202267 5000000000 16160385354055087779598345001)
    (Row.mk 44439 40960 16667 15360 6956030169 1250000000 6060597821429004468901445574)
    (Row.mk 16667 15360 26671 24576 6956030169 1250000000 9697681812562098299384523243)
    (Row.mk 26671 24576 22229 20480 6956030169 1250000000 8082005922717440654210285089) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
end
