/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1823 1024 218779 122880 61481159739 10000000000 64657661816501803893022955553)
    (Row.mk 218779 122880 109399 61440 61481159739 10000000000 32330617795119420691171192371)
    (Row.mk 109399 61440 72939 40960 61481159739 10000000000 21554936452144815545998062136)
    (Row.mk 72939 40960 54709 30720 12297125893 2000000000 16167095778772467486389043797)
    (Row.mk 54709 30720 43771 24576 12297125893 2000000000 12934391373241272262321290220)
    (Row.mk 43771 24576 36479 20480 12297125893 2000000000 10779255101630861743966989966) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
end
