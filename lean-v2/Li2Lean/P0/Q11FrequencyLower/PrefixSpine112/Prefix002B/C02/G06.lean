/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15883 20480 95317 122880 21878646023 5000000000 41186018079710588976133627599)
    (Row.mk 95317 122880 11917 15360 21878646023 5000000000 5148711301692820433682142175)
    (Row.mk 11917 15360 6357 8192 21878646023 5000000000 2746224181213260501606209772)
    (Row.mk 6357 8192 47687 61440 5472407187 1250000000 20598517496843711644583409304)
    (Row.mk 47687 61440 95393 122880 5472407187 1250000000 41200707240015910070179660102)
    (Row.mk 95393 122880 7951 10240 5472407187 1250000000 3433698288099347027527657562) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C02
end
