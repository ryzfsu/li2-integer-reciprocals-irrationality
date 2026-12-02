/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2487 2048 149239 122880 11803670237 2000000000 51514266173318728122409312156)
    (Row.mk 149239 122880 74629 61440 11803670237 2000000000 25758939494662631684894484750)
    (Row.mk 74629 61440 49759 40960 11803670237 2000000000 17173830596806874081174686536)
    (Row.mk 49759 40960 9331 7680 29514292869 5000000000 3220319036037996333612001898)
    (Row.mk 9331 7680 29863 24576 29514292869 5000000000 10305743469578071270835285243)
    (Row.mk 29863 24576 24889 20480 29514292869 5000000000 8588721684045167016998140785) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C00
end
