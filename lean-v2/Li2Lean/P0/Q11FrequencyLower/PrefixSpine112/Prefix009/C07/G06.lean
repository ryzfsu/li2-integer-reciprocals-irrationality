/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32679 20480 196093 122880 60282746001 10000000000 60384814739147411861294461868)
    (Row.mk 196093 122880 12257 7680 60282746001 10000000000 3774274905997291298436571895)
    (Row.mk 12257 7680 65377 40960 60282746001 10000000000 20130660747835912215616935642)
    (Row.mk 65377 40960 19615 12288 12056669011 2000000000 6039556598180228755921800883)
    (Row.mk 19615 12288 196169 122880 12056669011 2000000000 60399149710841961199006057154)
    (Row.mk 196169 122880 16349 10240 12056669011 2000000000 5033561119219033738153900066) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C07
end
