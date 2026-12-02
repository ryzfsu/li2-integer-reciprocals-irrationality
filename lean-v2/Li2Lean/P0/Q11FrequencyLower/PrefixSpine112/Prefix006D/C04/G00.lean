/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 337 256 161779 122880 1218130391 200000000 53895624937516961574033968207)
    (Row.mk 161779 122880 80899 61440 1218130391 200000000 26949614277035951521915433569)
    (Row.mk 80899 61440 53939 40960 1218130391 200000000 17967610719202009691827078415)
    (Row.mk 53939 40960 40459 30720 1903540013 312500000 13476608937030487740826777396)
    (Row.mk 40459 30720 32371 24576 1903540013 312500000 10782007865124455858799105267)
    (Row.mk 32371 24576 26979 20480 1903540013 312500000 8985607148351603991140219263) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
end
