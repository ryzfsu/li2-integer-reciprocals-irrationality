/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7989 10240 95887 122880 43976339283 10000000000 41296175434869566888790842506)
    (Row.mk 95887 122880 47953 61440 43976339283 10000000000 20649923448407527055787051456)
    (Row.mk 47953 61440 6395 8192 43976339283 10000000000 2753567888654516249427986628)
    (Row.mk 6395 8192 11993 15360 10999542487 2500000000 5163398716735669148866886576)
    (Row.mk 11993 15360 95963 122880 10999542487 2500000000 41310861109025597068449519639)
    (Row.mk 95963 122880 15997 20480 10999542487 2500000000 6885755409207697863219170628) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
end
