/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36707 20480 220261 122880 6159876209 1000000000 64936393615790135029607774278)
    (Row.mk 220261 122880 5507 3072 6159876209 1000000000 1623499170125723804254954142)
    (Row.mk 5507 3072 73433 40960 6159876209 1000000000 21647846662274342484373575265)
    (Row.mk 73433 40960 110159 61440 30801670697 5000000000 32473556580586794817905409363)
    (Row.mk 110159 61440 220337 122880 30801670697 5000000000 64950686328081867202750662726)
    (Row.mk 220337 122880 18363 10240 30801670697 5000000000 5412854957295757363795484538) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
end
