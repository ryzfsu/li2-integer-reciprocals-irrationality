/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26903 20480 161437 122880 60865571719 10000000000 53830757609987458068040665480)
    (Row.mk 161437 122880 10091 7680 60865571719 10000000000 3364647591335276057077561849)
    (Row.mk 10091 7680 10765 8192 60865571719 10000000000 3589197686644895715967998763)
    (Row.mk 10765 8192 80747 61440 60872441753 10000000000 26920784562458569310131628082)
    (Row.mk 80747 61440 161513 122880 60872441753 10000000000 53845172937098148916833761582)
    (Row.mk 161513 122880 13461 10240 60872441753 10000000000 4487398061351590773234700257) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C03
end
