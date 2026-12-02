/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3643 5120 87451 122880 2536987217 625000000 39663068925990389570124021250)
    (Row.mk 87451 122880 8747 12288 2536987217 625000000 3966675404437479198574220083)
    (Row.mk 8747 12288 29163 40960 2536987217 625000000 13223479710030816957993767705)
    (Row.mk 29163 40960 21877 30720 40615728243 10000000000 9918531045788117218586139121)
    (Row.mk 21877 30720 87527 122880 40615728243 10000000000 39677809203563945164072525941)
    (Row.mk 87527 122880 14591 20480 40615728243 10000000000 6613582365222662576637602832) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C01
end
