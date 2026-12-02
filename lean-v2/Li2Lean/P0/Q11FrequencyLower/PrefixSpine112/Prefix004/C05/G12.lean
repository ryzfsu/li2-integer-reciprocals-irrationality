/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10193 10240 24467 24576 13189077239 2500000000 9276380919543428266616526573)
    (Row.mk 24467 24576 61177 61440 13189077239 2500000000 23192771079902931265211207401)
    (Row.mk 61177 61440 40791 40960 13189077239 2500000000 15463059900488671972116713275)
    (Row.mk 40791 40960 15299 15360 6596554277 1250000000 5799102152837800843186048360)
    (Row.mk 15299 15360 122411 122880 6596554277 1250000000 46396454723519838738539742458)
    (Row.mk 122411 122880 4081 4096 6596554277 1250000000 1546669740130770469430306613) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C05
end
