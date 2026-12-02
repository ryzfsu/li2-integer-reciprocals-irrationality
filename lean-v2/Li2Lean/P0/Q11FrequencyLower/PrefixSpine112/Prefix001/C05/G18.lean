/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13109 20480 78673 122880 36714936819 10000000000 37956892875545160492876364721)
    (Row.mk 78673 122880 19673 30720 36714936819 10000000000 9490148530054490415160036399)
    (Row.mk 19673 30720 26237 40960 36714936819 10000000000 12654765109206136042696081344)
    (Row.mk 26237 40960 7873 12288 7348284323 2000000000 3796799649775740007914717104)
    (Row.mk 7873 12288 78749 122880 7348284323 2000000000 37971697630645833338185878389)
    (Row.mk 78749 122880 1641 2560 7348284323 2000000000 791154140131137486921814906) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
end
