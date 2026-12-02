/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8939 10240 107287 122880 48084421629 10000000000 43494113812970111154369054619)
    (Row.mk 107287 122880 53653 61440 48084421629 10000000000 21748884601058118569153931947)
    (Row.mk 53653 61440 7155 8192 48084421629 10000000000 2900094971099267009425928189)
    (Row.mk 7155 8192 6709 7680 48103697993 10000000000 2719067494130916228227285174)
    (Row.mk 6709 7680 107363 122880 48103697993 10000000000 43508735220939443016276579241)
    (Row.mk 107363 122880 17897 20480 48103697993 10000000000 7252065085171599240445161250) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
end
