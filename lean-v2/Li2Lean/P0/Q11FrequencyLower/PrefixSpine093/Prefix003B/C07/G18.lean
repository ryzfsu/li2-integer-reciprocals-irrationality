/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18733 20480 112417 122880 12442654379 2500000000 44480189042861085392273283931)
    (Row.mk 112417 122880 28109 30720 12442654379 2500000000 11120959490805229427420236938)
    (Row.mk 28109 30720 7497 8192 12442654379 2500000000 2965832457361239248784210165)
    (Row.mk 7497 8192 56237 61440 12447201057 2500000000 22245567867229898662435142041)
    (Row.mk 56237 61440 112493 122880 12447201057 2500000000 44494784585350240449810045931)
    (Row.mk 112493 122880 293 320 12447201057 2500000000 115881337013269825944422850) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C07
end
