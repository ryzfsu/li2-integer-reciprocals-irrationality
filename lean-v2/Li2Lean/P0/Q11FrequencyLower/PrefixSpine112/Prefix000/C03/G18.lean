/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2105 4096 63169 122880 14298969181 5000000000 34923173710547491626505569701)
    (Row.mk 63169 122880 15797 30720 14298969181 5000000000 8731727361351845348592770041)
    (Row.mk 15797 30720 21069 40960 14298969181 5000000000 11643548377471563665833616580)
    (Row.mk 21069 40960 31613 61440 7158335987 2500000000 17467190385792385848288070026)
    (Row.mk 31613 61440 12649 24576 7158335987 2500000000 6987623272586593598042989516)
    (Row.mk 12649 24576 659 1280 7158335987 2500000000 363977624025777266862465736) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
end
