/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11817 20480 70921 122880 4115404509 1250000000 36443545565896492779519442264)
    (Row.mk 70921 122880 3547 6144 4115404509 1250000000 1822363148981314886167027322)
    (Row.mk 3547 6144 23653 40960 4115404509 1250000000 12150326783748512423900342100)
    (Row.mk 23653 40960 35489 61440 32952658499 10000000000 18227348840383546883012185665)
    (Row.mk 35489 61440 70997 122880 32952658499 10000000000 36458414968203844147900807611)
    (Row.mk 70997 122880 2959 5120 32952658499 10000000000 1519255508898694165082855133) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
end
