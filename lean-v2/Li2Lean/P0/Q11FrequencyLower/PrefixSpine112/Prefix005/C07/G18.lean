/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22989 20480 137953 122880 11345697937 2000000000 49365503431300333724741226986)
    (Row.mk 137953 122880 34493 30720 11345697937 2000000000 12342281422986449381263558574)
    (Row.mk 34493 30720 45997 40960 11345697937 2000000000 16457582645215707213236350992)
    (Row.mk 45997 40960 13801 12288 56741321021 10000000000 4937637016240803512795298232)
    (Row.mk 13801 12288 138029 122880 56741321021 10000000000 49379992372232265937428214980)
    (Row.mk 138029 122880 719 640 56741321021 10000000000 257206325860018442211418218) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
end
