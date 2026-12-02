/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4301 2560 206467 122880 60647743619 10000000000 62340211542326406798465597670)
    (Row.mk 206467 122880 103243 61440 60647743619 10000000000 31171895239568589609588970708)
    (Row.mk 103243 61440 13767 8192 60647743619 10000000000 4156491293835591981964601148)
    (Row.mk 13767 8192 51631 30720 30325415703 5000000000 15587737081879489306507311169)
    (Row.mk 51631 30720 206543 122880 30325415703 5000000000 62354527239090860269498346316)
    (Row.mk 206543 122880 34427 20480 30325415703 5000000000 10393017690375672847427289435) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C06
end
