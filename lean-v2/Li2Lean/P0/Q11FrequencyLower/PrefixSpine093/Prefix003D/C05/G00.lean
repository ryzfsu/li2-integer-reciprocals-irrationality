/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 987 1024 118459 122880 10326426141 2000000000 45639407754850891456267659617)
    (Row.mk 118459 122880 59239 61440 10326426141 2000000000 22821524793547485548211454245)
    (Row.mk 59239 61440 39499 40960 10326426141 2000000000 15215563799299073206972493846)
    (Row.mk 39499 40960 29629 30720 25824528991 5000000000 11412583296815692168537146265)
    (Row.mk 29629 30720 23707 24576 25824528991 5000000000 9130794991039349646583913317)
    (Row.mk 23707 24576 19759 20480 25824528991 5000000000 7609602783617381101188176554) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C05
end
