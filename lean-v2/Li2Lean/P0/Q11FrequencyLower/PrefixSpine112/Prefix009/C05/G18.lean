/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6513 4096 195409 122880 12055442043 2000000000 60255793314135380918659772321)
    (Row.mk 195409 122880 48857 30720 12055442043 2000000000 15064844351334956927001606100)
    (Row.mk 48857 30720 65149 40960 12055442043 2000000000 20087653829075502045353079361)
    (Row.mk 65149 40960 97733 61440 3013877609 500000000 30133272779898539299991117089)
    (Row.mk 97733 61440 39097 24576 3013877609 500000000 12054025924610641419437805532)
    (Row.mk 39097 24576 4073 2560 3013877609 500000000 1255702368270761525530505180) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C05
end
