/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5923 5120 142171 122880 57644041903 10000000000 50169236238548339825533559074)
    (Row.mk 142171 122880 14219 12288 57644041903 10000000000 5017285482711323181911906509)
    (Row.mk 14219 12288 47403 40960 57644041903 10000000000 16725491133178434752594975883)
    (Row.mk 47403 40960 35557 30720 57655937193 10000000000 12545022988954512350168728455)
    (Row.mk 35557 30720 142247 122880 57655937193 10000000000 50183710495964958484105045377)
    (Row.mk 142247 122880 23711 20480 57655937193 10000000000 8364554836663253620323926541) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C01
end
