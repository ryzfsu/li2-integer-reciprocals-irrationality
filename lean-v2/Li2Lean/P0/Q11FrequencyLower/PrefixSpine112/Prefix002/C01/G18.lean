/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15237 20480 91441 122880 42231398253 10000000000 40436240497611715832830264316)
    (Row.mk 91441 122880 4573 6144 42231398253 10000000000 2021995947529940353416428402)
    (Row.mk 4573 6144 30493 40960 42231398253 10000000000 13481199124252404366631234070)
    (Row.mk 30493 40960 45749 61440 4225430719 1000000000 20223637882047672472661507443)
    (Row.mk 45749 61440 91517 122880 4225430719 1000000000 40450954124621610492543392107)
    (Row.mk 91517 122880 1907 2560 4225430719 1000000000 842804842798841968772880055) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
end
