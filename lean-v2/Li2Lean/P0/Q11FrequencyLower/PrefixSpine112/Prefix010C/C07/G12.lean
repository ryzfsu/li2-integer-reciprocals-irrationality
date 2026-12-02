/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18173 10240 43619 24576 30713935121 5000000000 12905800185760835542829122339)
    (Row.mk 43619 24576 109057 61440 30713935121 5000000000 32266287487433912964796589674)
    (Row.mk 109057 61440 72711 40960 30713935121 5000000000 21512049671114948383995833319)
    (Row.mk 72711 40960 27269 15360 6143228623 1000000000 8067465380529561970428827759)
    (Row.mk 27269 15360 218171 122880 6143228623 1000000000 64543297067544037864179512411)
    (Row.mk 218171 122880 7273 4096 6143228623 1000000000 2151562369442291042424185561) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C07
end
