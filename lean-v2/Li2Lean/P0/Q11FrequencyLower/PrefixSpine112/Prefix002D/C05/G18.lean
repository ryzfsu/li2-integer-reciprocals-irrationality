/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3473 4096 104209 122880 47025185597 10000000000 42901609116930268540917462330)
    (Row.mk 104209 122880 26057 30720 47025185597 10000000000 10726317150844961293353177312)
    (Row.mk 26057 30720 34749 40960 47025185597 10000000000 14302976021338500663140128277)
    (Row.mk 34749 40960 52133 61440 4704512993 1000000000 21456293749421921498459970976)
    (Row.mk 52133 61440 20857 24576 4704512993 1000000000 8583249381574293980970294902)
    (Row.mk 20857 24576 2173 2560 4704512993 1000000000 894164714398020460919489804) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C05
end
