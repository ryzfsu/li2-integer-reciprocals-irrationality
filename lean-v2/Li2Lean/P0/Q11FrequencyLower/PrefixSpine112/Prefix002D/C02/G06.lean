/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17099 20480 102613 122880 46461654137 10000000000 42594119418460214805058850833)
    (Row.mk 102613 122880 12829 15360 46461654137 10000000000 5324722637136617500430979906)
    (Row.mk 12829 15360 34217 40960 46461654137 10000000000 14200480916449565178337470363)
    (Row.mk 34217 40960 10267 12288 46481950167 10000000000 4260510437523428222504546292)
    (Row.mk 10267 12288 102689 122880 46481950167 10000000000 42608765974756498512128482183)
    (Row.mk 102689 122880 8559 10240 46481950167 10000000000 3551035628993511704099920563) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C02
end
