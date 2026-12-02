/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15997 20480 96001 122880 1760799487 400000000 41318203772554832527205246992)
    (Row.mk 96001 122880 4801 6144 1760799487 400000000 2066093753047961965770704306)
    (Row.mk 4801 6144 32013 40960 1760799487 400000000 13775182106822370316051171043)
    (Row.mk 32013 40960 48029 61440 4404179099 1000000000 20664608775543074015925329876)
    (Row.mk 48029 61440 96077 122880 4404179099 1000000000 41332888752824048376444167462)
    (Row.mk 96077 122880 1001 1280 4404179099 1000000000 430589165892588614548747945) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
end
