/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30969 20480 185833 122880 30377133187 5000000000 58448188763118137337565036663)
    (Row.mk 185833 122880 46463 30720 30377133187 5000000000 14612944442739530323218555095)
    (Row.mk 46463 30720 61957 40960 30377133187 5000000000 19485122256196294341152943430)
    (Row.mk 61957 40960 18589 12288 7593148139 1250000000 5845895575601230286778382547)
    (Row.mk 18589 12288 185909 122880 7593148139 1250000000 58462544733230260697234731343)
    (Row.mk 185909 122880 7747 5120 7593148139 1250000000 2436088904176859829844345059) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
end
