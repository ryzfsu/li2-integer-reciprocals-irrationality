/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4263 2560 204643 122880 60553934079 10000000000 61996594210929575334618968965)
    (Row.mk 204643 122880 102331 61440 60553934079 10000000000 31000086981144399565837421212)
    (Row.mk 102331 61440 68227 40960 60553934079 10000000000 20667917901697759062321584949)
    (Row.mk 68227 40960 10235 6144 60556712763 10000000000 3100366671967224556075372252)
    (Row.mk 10235 6144 204719 122880 60556712763 10000000000 62010913165043922210660908162)
    (Row.mk 204719 122880 34123 20480 60556712763 10000000000 10335748813698841897370700558) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
end
