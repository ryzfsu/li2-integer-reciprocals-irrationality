/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3959 2560 190051 122880 60369810361 10000000000 59244701398397851017659534933)
    (Row.mk 190051 122880 19007 12288 60369810361 10000000000 5924828818509104319516670233)
    (Row.mk 19007 12288 63363 40960 60369810361 10000000000 19750624987327082922596712991)
    (Row.mk 63363 40960 47527 30720 60367162379 10000000000 14813865432267561970400404787)
    (Row.mk 47527 30720 190127 122880 60367162379 10000000000 59259048486359820246822125134)
    (Row.mk 190127 122880 31691 20480 60367162379 10000000000 9877105872308624189659447635) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C02
end
