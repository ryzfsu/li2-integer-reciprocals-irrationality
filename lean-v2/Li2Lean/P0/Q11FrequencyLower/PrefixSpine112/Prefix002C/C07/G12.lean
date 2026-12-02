/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1689 2048 101359 122880 46011934679 10000000000 42352389966313939520507345883)
    (Row.mk 101359 122880 50689 61440 46011934679 10000000000 21178026700491914924817618352)
    (Row.mk 50689 61440 33799 40960 46011934679 10000000000 14119905602940855005330129215)
    (Row.mk 33799 40960 12677 15360 46032510001 10000000000 5295422523729638219702917327)
    (Row.mk 12677 15360 20287 24576 46032510001 10000000000 8473408708806882070821874876)
    (Row.mk 20287 24576 16909 20480 46032510001 10000000000 7061784478570239104609228707) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
end
