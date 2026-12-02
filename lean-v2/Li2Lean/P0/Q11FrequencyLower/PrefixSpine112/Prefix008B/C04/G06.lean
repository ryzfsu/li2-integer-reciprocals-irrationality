/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30627 20480 183781 122880 61320493051 10000000000 58060515416286052218518166055)
    (Row.mk 183781 122880 4595 3072 61320493051 10000000000 1451602638447284988118053839)
    (Row.mk 4595 3072 61273 40960 61320493051 10000000000 19355898549693888945475733983)
    (Row.mk 61273 40960 91919 61440 61305299967 10000000000 29035642874929392906006235836)
    (Row.mk 91919 61440 183857 122880 61305299967 10000000000 58074875840224687626606254597)
    (Row.mk 183857 122880 15323 10240 61305299967 10000000000 4839872160015108581019899662) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C04
end
