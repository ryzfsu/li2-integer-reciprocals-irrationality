/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29753 20480 178537 122880 2474786171 400000000 57069236762343449624936429053)
    (Row.mk 178537 122880 44639 30720 2474786171 400000000 14268207458525210868956983059)
    (Row.mk 44639 30720 11905 8192 2474786171 400000000 3805094859659399378345946182)
    (Row.mk 11905 8192 89297 61440 61867860439 10000000000 28540007972357981157399519187)
    (Row.mk 89297 61440 178613 122880 61867860439 10000000000 57083608983577828958668431541)
    (Row.mk 178613 122880 7443 5120 61867860439 10000000000 2378633417144944193467105568) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
end
