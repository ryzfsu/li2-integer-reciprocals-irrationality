/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13907 20480 83461 122880 38878036931 10000000000 38888455787507925843617562136)
    (Row.mk 83461 122880 2087 3072 38878036931 10000000000 972303699328549209528620434)
    (Row.mk 2087 3072 27833 40960 38878036931 10000000000 12965280041372762151847446374)
    (Row.mk 27833 40960 41759 61440 38903067203 10000000000 19449766120223374342785285696)
    (Row.mk 41759 61440 83537 122880 38903067203 10000000000 38903224322137219851067551264)
    (Row.mk 83537 122880 6963 10240 38903067203 10000000000 3242243030766630074571520003) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C00
end
