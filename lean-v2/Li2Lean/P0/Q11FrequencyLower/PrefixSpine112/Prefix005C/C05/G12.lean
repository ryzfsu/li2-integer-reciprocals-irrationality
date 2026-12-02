/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12017 10240 144223 122880 58064103943 10000000000 50559951237871541327360542306)
    (Row.mk 144223 122880 72121 61440 58064103943 10000000000 25281784051491697788892862074)
    (Row.mk 72121 61440 48087 40960 58064103943 10000000000 16855728317441253674388656424)
    (Row.mk 48087 40960 3607 3072 58075530831 10000000000 1264270044647400540452192941)
    (Row.mk 3607 3072 144299 122880 58075530831 10000000000 50574418603703560334371621436)
    (Row.mk 144299 122880 24053 20480 58075530831 10000000000 8429672567624959860239079717) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
end
