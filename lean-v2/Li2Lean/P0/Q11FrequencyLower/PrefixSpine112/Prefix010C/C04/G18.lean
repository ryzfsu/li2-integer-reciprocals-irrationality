/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36137 20480 216841 122880 61331901329 10000000000 64293097051156760843467096813)
    (Row.mk 216841 122880 10843 6144 61331901329 10000000000 3214833580036941072191216031)
    (Row.mk 10843 6144 72293 40960 61331901329 10000000000 21433415380883480221510255175)
    (Row.mk 72293 40960 108449 61440 30668106647 5000000000 32151910338446448833316664337)
    (Row.mk 108449 61440 216917 122880 30668106647 5000000000 64307395203467471324025500279)
    (Row.mk 216917 122880 9039 5120 30668106647 5000000000 2679623738432310009313695474) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
end
