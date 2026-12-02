/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 3777 4096 113329 122880 2503008437 500000000 44655311191413290787607690861)
    (Row.mk 113329 122880 28337 30720 2503008437 500000000 11164739751596225244124610947)
    (Row.mk 28337 30720 37789 40960 2503008437 500000000 14887535599488586648946609390)
    (Row.mk 37789 40960 56693 61440 50078164061 10000000000 22333127283830738003206644596)
    (Row.mk 56693 61440 22681 24576 50078164061 10000000000 8933980462795531119182199592)
    (Row.mk 22681 24576 2363 2560 50078164061 10000000000 930698959112914651869309248) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
end
