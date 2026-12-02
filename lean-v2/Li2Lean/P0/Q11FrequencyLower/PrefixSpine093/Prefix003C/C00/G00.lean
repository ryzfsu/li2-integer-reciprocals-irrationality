/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 293 320 112531 122880 9961395789 2000000000 44502082217701608615569933844)
    (Row.mk 112531 122880 11255 12288 9961395789 2000000000 4450573099917391805758818969)
    (Row.mk 11255 12288 37523 40960 9961395789 2000000000 14836459919172743611818354113)
    (Row.mk 37523 40960 28147 30720 49825141707 10000000000 11128257123185058598605039927)
    (Row.mk 28147 30720 112607 122880 49825141707 10000000000 44516677204845614279049590161)
    (Row.mk 112607 122880 18771 20480 49825141707 10000000000 7420054315640009022339059254) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
end
