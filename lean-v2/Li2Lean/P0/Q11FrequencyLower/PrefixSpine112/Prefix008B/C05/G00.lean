/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7671 5120 184123 122880 61216552873 10000000000 58125136013249820369881548740)
    (Row.mk 184123 122880 92071 61440 61216552873 10000000000 29064362973839438820770628966)
    (Row.mk 92071 61440 61387 40960 61216552873 10000000000 19377438623909183652222569800)
    (Row.mk 61387 40960 9209 6144 61194599159 10000000000 2906795289269888164922922998)
    (Row.mk 9209 6144 184199 122880 61194599159 10000000000 58139495688691437169602048962)
    (Row.mk 184199 122880 30703 20480 61194599159 10000000000 9690514263601749098738294889) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C05
end
