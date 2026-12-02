/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3665 2048 219919 122880 61571371713 10000000000 64872074935038149720128340297)
    (Row.mk 219919 122880 109969 61440 61571371713 10000000000 32437824129246374722608020223)
    (Row.mk 109969 61440 73319 40960 61571371713 10000000000 21626407191493480972154587319)
    (Row.mk 73319 40960 27497 15360 61575926531 10000000000 8110349360375307977196493514)
    (Row.mk 27497 15360 43999 24576 61575926531 10000000000 12977273636812009111581346134)
    (Row.mk 43999 24576 36669 20480 61575926531 10000000000 10814990246275736878762813817) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C03
end
