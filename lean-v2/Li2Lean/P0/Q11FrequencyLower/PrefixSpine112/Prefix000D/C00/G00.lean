/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 377 640 72403 122880 33679974689 10000000000 36733378351188705312745941008)
    (Row.mk 72403 122880 36211 61440 33679974689 10000000000 18368546259286690679602969064)
    (Row.mk 36211 61440 24147 40960 33679974689 10000000000 12246935548278772319214603919)
    (Row.mk 24147 40960 3623 6144 33708747729 10000000000 1837226036499499091571016437)
    (Row.mk 3623 6144 72479 122880 33708747729 10000000000 36748234774046840524725049365)
    (Row.mk 72479 122880 12083 20480 33708747729 10000000000 6125324796169892067555452957) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C00
end
