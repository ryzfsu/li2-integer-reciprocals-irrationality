/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23559 20480 141373 122880 57476159027 10000000000 50017240895452418999615335730)
    (Row.mk 141373 122880 8837 7680 57476159027 10000000000 3126303760323927842867918248)
    (Row.mk 8837 7680 47137 40960 57476159027 10000000000 16674826472874282953946134175)
    (Row.mk 47137 40960 14143 12288 11497646791 2000000000 5002809865577596469077181202)
    (Row.mk 14143 12288 141449 122880 11497646791 2000000000 50031717876645727497045895504)
    (Row.mk 141449 122880 11789 10240 11497646791 2000000000 4169611423436305897205376216) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
end
