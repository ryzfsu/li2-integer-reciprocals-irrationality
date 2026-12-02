/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6569 5120 31535 24576 12074701023 2000000000 10623386818350278656235978927)
    (Row.mk 31535 24576 78847 61440 12074701023 2000000000 26560270291614468929640366507)
    (Row.mk 78847 61440 52571 40960 12074701023 2000000000 17708049020368206721664150788)
    (Row.mk 52571 40960 39433 30720 60381510123 10000000000 13281938381345302552255307010)
    (Row.mk 39433 30720 157751 122880 60381510123 10000000000 53131359976061477239535631875)
    (Row.mk 157751 122880 5259 4096 60381510123 10000000000 1771165547104939658081083332) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
end
