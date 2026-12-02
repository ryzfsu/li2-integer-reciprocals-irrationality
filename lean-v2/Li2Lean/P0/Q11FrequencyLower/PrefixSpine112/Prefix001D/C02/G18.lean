/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2941 4096 88249 122880 5115685783 1250000000 39817815876181310410362837077)
    (Row.mk 88249 122880 22067 30720 5115685783 1250000000 9955374907590074496962303000)
    (Row.mk 22067 30720 29429 40960 5115685783 1250000000 13275061117417297030882187878)
    (Row.mk 29429 40960 44153 61440 4094920907 1000000000 19914433520932524193224964519)
    (Row.mk 44153 61440 17665 24576 4094920907 1000000000 7966510139841745027700617028)
    (Row.mk 17665 24576 3681 5120 4094920907 1000000000 1659843096845494717801650632) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
end
