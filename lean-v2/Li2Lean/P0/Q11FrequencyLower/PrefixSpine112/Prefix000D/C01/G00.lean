/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 607 1024 72859 122880 16954747569 5000000000 36822507044004369898431178131)
    (Row.mk 72859 122880 36439 61440 16954747569 5000000000 18413110113949232705242954501)
    (Row.mk 36439 61440 24299 40960 16954747569 5000000000 12276644456989556647929436276)
    (Row.mk 24299 40960 18229 30720 33938079367 10000000000 9208411618306832419681278185)
    (Row.mk 18229 30720 14587 24576 33938079367 10000000000 7367471906937357136434235376)
    (Row.mk 14587 24576 12159 20480 33938079367 10000000000 6140178759226562318367174513) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
end
