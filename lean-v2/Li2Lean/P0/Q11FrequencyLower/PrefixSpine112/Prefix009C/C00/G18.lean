/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33401 20480 40085 24576 60379896151 10000000000 12240334975754455501914222270)
    (Row.mk 40085 24576 50111 30720 60379896151 10000000000 15301314141652309298641526837)
    (Row.mk 50111 30720 66821 40960 60379896151 10000000000 20402946081851261039357289795)
    (Row.mk 66821 40960 100241 61440 60381787163 10000000000 30606209957803738113300597371)
    (Row.mk 100241 61440 200501 122880 60381787163 10000000000 61216001576771877097476628330)
    (Row.mk 200501 122880 1671 1024 60381787163 10000000000 510163193575404549491172723) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
end
