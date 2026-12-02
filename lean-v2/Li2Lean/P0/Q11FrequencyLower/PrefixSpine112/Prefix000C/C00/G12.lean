/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5747 10240 68983 122880 31906541753 10000000000 36064145786620505537968184230)
    (Row.mk 68983 122880 34501 61440 31906541753 10000000000 18033933782148158367115896089)
    (Row.mk 34501 61440 23007 40960 31906541753 10000000000 12023863099506220253279406747)
    (Row.mk 23007 40960 863 1536 31936920711 10000000000 450941387366262329188702528)
    (Row.mk 863 1536 69059 122880 31936920711 10000000000 36079032636656736474225012553)
    (Row.mk 69059 122880 11513 20480 31936920711 10000000000 6013792373433224748076500430) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
end
