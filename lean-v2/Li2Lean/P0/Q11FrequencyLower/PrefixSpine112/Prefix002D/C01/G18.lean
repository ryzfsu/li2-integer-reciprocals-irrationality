/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17061 20480 20477 24576 46380343607 10000000000 8510035442997023094865867369)
    (Row.mk 20477 24576 25601 30720 46380343607 10000000000 10638459802668202817524928356)
    (Row.mk 25601 30720 34141 40960 46380343607 10000000000 14185833726633913647557759587)
    (Row.mk 34141 40960 51221 61440 46400690209 10000000000 21280581561339367020678824215)
    (Row.mk 51221 61440 102461 122880 46400690209 10000000000 42564825039010617715893397926)
    (Row.mk 102461 122880 427 512 46400690209 10000000000 177368695537100902989702464) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
end
