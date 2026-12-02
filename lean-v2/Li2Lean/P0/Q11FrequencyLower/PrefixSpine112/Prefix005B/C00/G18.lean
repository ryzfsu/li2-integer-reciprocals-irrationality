/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4613 4096 138409 122880 14207697901 2500000000 49452433017744733536526703597)
    (Row.mk 138409 122880 34607 30720 14207697901 2500000000 12364013718189454951042190441)
    (Row.mk 34607 30720 46149 40960 14207697901 2500000000 16486558903638652618013124888)
    (Row.mk 46149 40960 69233 61440 56843523229 10000000000 24731649266111425091259951337)
    (Row.mk 69233 61440 27697 24576 56843523229 10000000000 9893384067336439636884891342)
    (Row.mk 27697 24576 5771 5120 56843523229 10000000000 2061272588512404256392322620) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C00
end
