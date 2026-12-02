/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19189 20480 115153 122880 1012602119 200000000 45005397842022904859785572620)
    (Row.mk 115153 122880 28793 30720 1012602119 200000000 11252260871198028679909468608)
    (Row.mk 28793 30720 38397 40960 1012602119 200000000 15004229701733522884926633965)
    (Row.mk 38397 40960 11521 12288 50647720109 10000000000 4501633470325369928175084831)
    (Row.mk 11521 12288 115229 122880 50647720109 10000000000 45019980278956937424106680879)
    (Row.mk 115229 122880 2401 2560 50647720109 10000000000 937992204839910669024437478) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C05
end
