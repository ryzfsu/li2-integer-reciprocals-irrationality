/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35339 20480 212053 122880 30494444219 5000000000 63392062535551215969319167733)
    (Row.mk 212053 122880 26509 15360 30494444219 5000000000 7924454882456358959271363159)
    (Row.mk 26509 15360 70697 40960 30494444219 5000000000 21133071858582786378522846207)
    (Row.mk 70697 40960 21211 12288 30496363747 5000000000 6340279208384503254703873467)
    (Row.mk 21211 12288 212129 122880 30496363747 5000000000 63406368583942245793539831408)
    (Row.mk 212129 122880 17679 10240 30496363747 5000000000 5284162089670112704295880567) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
end
