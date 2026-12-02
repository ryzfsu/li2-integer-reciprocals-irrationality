/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36859 20480 221173 122880 12334501613 2000000000 65107898322784150354312299742)
    (Row.mk 221173 122880 27649 15360 12334501613 2000000000 8138933894507086319292795640)
    (Row.mk 27649 15360 73737 40960 12334501613 2000000000 21705014660647720893431760769)
    (Row.mk 73737 40960 22123 12288 12335430081 2000000000 6511861680044478247368296843)
    (Row.mk 22123 12288 221249 122880 12335430081 2000000000 65122189611562765406706353674)
    (Row.mk 221249 122880 18439 10240 12335430081 2000000000 5427146867941527223527552649) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C06
end
