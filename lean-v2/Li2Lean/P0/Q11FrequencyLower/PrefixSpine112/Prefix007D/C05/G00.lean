/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7367 5120 176827 122880 30949649079 5000000000 56745815131664923972804515528)
    (Row.mk 176827 122880 88423 61440 30949649079 5000000000 28374704599511207301859771154)
    (Row.mk 88423 61440 11791 8192 30949649079 5000000000 3783533550348271837405779151)
    (Row.mk 11791 8192 44221 30720 61899006573 10000000000 14189149325068008035161615495)
    (Row.mk 44221 30720 176903 122880 61899006573 10000000000 56760191334168397094789547187)
    (Row.mk 176903 122880 29487 20480 61899006573 10000000000 9460630892819215105455494806) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
end
