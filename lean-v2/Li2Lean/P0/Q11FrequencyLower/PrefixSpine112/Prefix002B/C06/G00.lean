/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2021 2560 97027 122880 11102602509 2500000000 41516412185576519678147956514)
    (Row.mk 97027 122880 48523 61440 11102602509 2500000000 20760040962259319599443829011)
    (Row.mk 48523 61440 6471 8192 11102602509 2500000000 2768250108998405762804743779)
    (Row.mk 6471 8192 24271 30720 173562397 39062500 10381855329239103209930581471)
    (Row.mk 24271 30720 97103 122880 173562397 39062500 41531090970467167096301596082)
    (Row.mk 97103 122880 16187 20480 173562397 39062500 6922460099252649198327105492) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C06
end
