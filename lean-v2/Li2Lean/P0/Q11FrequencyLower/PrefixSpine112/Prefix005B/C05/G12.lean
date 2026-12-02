/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11713 10240 28115 24576 57305770611 10000000000 9973043361908421530094824166)
    (Row.mk 28115 24576 70297 61440 57305770611 10000000000 24934418383338368062509703675)
    (Row.mk 70297 61440 46871 40960 57305770611 10000000000 16624152235790501503503614809)
    (Row.mk 46871 40960 17579 15360 57318023913 10000000000 6234509578953749044732715075)
    (Row.mk 17579 15360 140651 122880 57318023913 10000000000 49879696539455778162618350888)
    (Row.mk 140651 122880 4689 4096 57318023913 10000000000 1662777214361747978845159829) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C05
end
