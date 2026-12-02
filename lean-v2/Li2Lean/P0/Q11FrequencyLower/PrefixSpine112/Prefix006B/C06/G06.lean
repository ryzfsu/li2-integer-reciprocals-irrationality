/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5183 4096 155509 122880 60057375241 10000000000 52705704195317062059013484557)
    (Row.mk 155509 122880 19441 15360 60057375241 10000000000 6588664031969948702388523810)
    (Row.mk 19441 15360 51849 40960 60057375241 10000000000 17570973434093135673487784980)
    (Row.mk 51849 40960 77783 61440 30032993903 5000000000 26358264167439686487403428641)
    (Row.mk 77783 61440 31117 24576 30032993903 5000000000 10544027270712469080053442044)
    (Row.mk 31117 24576 12967 10240 30032993903 5000000000 4393645363194265118471053789) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C06
end
