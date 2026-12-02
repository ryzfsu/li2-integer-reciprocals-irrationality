/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3399 2048 203959 122880 60521403747 10000000000 61867717452009401614517321779)
    (Row.mk 203959 122880 101989 61440 60521403747 10000000000 30935648756164578052710519004)
    (Row.mk 101989 61440 67999 40960 60521403747 10000000000 20624959188013531808660308978)
    (Row.mk 67999 40960 12751 7680 7565507037 1250000000 3867403600446575856819634963)
    (Row.mk 12751 7680 40807 24576 7565507037 1250000000 12376407528328900947677552274)
    (Row.mk 40807 24576 34009 20480 7565507037 1250000000 10314269611256660324686956601) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
end
