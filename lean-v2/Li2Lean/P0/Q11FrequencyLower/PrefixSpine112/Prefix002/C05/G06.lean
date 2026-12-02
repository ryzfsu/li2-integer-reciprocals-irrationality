/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15503 20480 93037 122880 42867487259 10000000000 40745123875172647871450017116)
    (Row.mk 93037 122880 727 960 42867487259 10000000000 318349998184184422932390699)
    (Row.mk 727 960 6205 8192 42867487259 10000000000 2716831708656375599876555695)
    (Row.mk 6205 8192 46547 61440 1072250021 250000000 20378075730995442335470487665)
    (Row.mk 46547 61440 93113 122880 1072250021 250000000 40759827264019508356886932800)
    (Row.mk 93113 122880 7761 10240 1072250021 250000000 3396958586328304354387053943) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C05
end
