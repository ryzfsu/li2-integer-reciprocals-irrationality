/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3739 4096 112189 122880 49697750851 10000000000 44436400189817524583393764587)
    (Row.mk 112189 122880 7013 7680 49697750851 10000000000 2777503086785531171644749350)
    (Row.mk 7013 7680 37409 40960 49697750851 10000000000 14814566188029592096543213519)
    (Row.mk 37409 40960 56123 61440 6214498187 1250000000 22223673858192039504801175584)
    (Row.mk 56123 61440 22453 24576 6214498187 1250000000 8890199369092025357439028902)
    (Row.mk 22453 24576 9357 10240 6214498187 1250000000 3704553829276886465739868503) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C07
end
