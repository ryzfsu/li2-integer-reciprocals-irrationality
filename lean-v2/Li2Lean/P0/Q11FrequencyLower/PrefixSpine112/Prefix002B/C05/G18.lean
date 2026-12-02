/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16149 20480 96913 122880 4436724301 1000000000 41494393153322460541688512140)
    (Row.mk 96913 122880 24233 30720 4436724301 1000000000 10374515765832836675584900387)
    (Row.mk 24233 30720 32317 40960 4436724301 1000000000 13833910981603398214665222966)
    (Row.mk 32317 40960 9697 12288 44388833163 10000000000 4150540279776657219049118309)
    (Row.mk 9697 12288 96989 122880 44388833163 10000000000 41509072622208044430542210397)
    (Row.mk 96989 122880 2021 2560 44388833163 10000000000 864848800377961952479319783) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
end
