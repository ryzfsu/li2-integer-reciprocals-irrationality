/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31919 20480 191533 122880 603149037 100000000 59524441456905584146446379326)
    (Row.mk 191533 122880 2993 1920 603149037 100000000 930125429441853645107760221)
    (Row.mk 2993 1920 63857 40960 603149037 100000000 19843871167328749514147509067)
    (Row.mk 63857 40960 19159 12288 60313324471 10000000000 5953519951003017646389838902)
    (Row.mk 19159 12288 191609 122880 60313324471 10000000000 59538785508412163176595053914)
    (Row.mk 191609 122880 15969 10240 60313324471 10000000000 4961864291427829531709226630) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C05
end
