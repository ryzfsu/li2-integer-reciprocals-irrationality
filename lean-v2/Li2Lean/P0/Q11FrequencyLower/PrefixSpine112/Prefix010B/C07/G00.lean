/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1785 1024 214219 122880 61139119871 10000000000 63799735064535008049623601238)
    (Row.mk 214219 122880 107119 61440 61139119871 10000000000 31901655342518116253092693731)
    (Row.mk 107119 61440 71419 40960 61139119871 10000000000 21268962099229233474836059920)
    (Row.mk 71419 40960 53569 30720 61143188971 10000000000 15952615475622682846371507737)
    (Row.mk 53569 30720 42859 24576 61143188971 10000000000 12762807499889328934272750977)
    (Row.mk 42859 24576 35719 20480 61143188971 10000000000 10636268848092793210970368859) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
end
