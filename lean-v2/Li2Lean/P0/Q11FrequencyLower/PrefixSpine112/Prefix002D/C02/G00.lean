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

theorem g00 : chainSix packedCoefficients
    (Row.mk 427 512 102499 122880 46421024171 10000000000 42572148792366353400092723075)
    (Row.mk 102499 122880 51259 61440 46421024171 10000000000 21287905314701923860535034921)
    (Row.mk 51259 61440 34179 40960 46421024171 10000000000 14193157480007839080890819514)
    (Row.mk 34179 40960 25639 30720 11610336369 2500000000 10645783556058044283227861298)
    (Row.mk 25639 30720 20515 24576 11610336369 2500000000 8517359196407328033333981683)
    (Row.mk 20515 24576 17099 20480 11610336369 2500000000 7098409618907286121128842804) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C02
end
