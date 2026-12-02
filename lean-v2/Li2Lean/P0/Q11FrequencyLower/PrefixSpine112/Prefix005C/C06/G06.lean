/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24091 20480 28913 24576 726655847 125000000 10125010479921086688080033376)
    (Row.mk 28913 24576 18073 15360 726655847 125000000 6328583622668429177623407340)
    (Row.mk 18073 15360 48201 40960 726655847 125000000 16877428515792901903587323262)
    (Row.mk 48201 40960 72311 61440 11628763119 2000000000 25317951048851308314885156942)
    (Row.mk 72311 61440 144641 122880 11628763119 2000000000 50639518632322531521782579580)
    (Row.mk 144641 122880 2411 2048 11628763119 2000000000 844052252520696912577539302) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C06
end
