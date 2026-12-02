/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18201 20480 21845 24576 380726289 78125000 8773367392293260480914422817)
    (Row.mk 21845 24576 27311 30720 380726289 78125000 10967622463882907047234286066)
    (Row.mk 27311 30720 36421 40960 380726289 78125000 14624714241816554973351236560)
    (Row.mk 36421 40960 54641 61440 24375913361 5000000000 21938897785613221727538267360)
    (Row.mk 54641 61440 109301 122880 24375913361 5000000000 43881448392867992603191101499)
    (Row.mk 109301 122880 911 1024 24375913361 5000000000 365709176586502826054159500) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C00
end
