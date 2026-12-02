/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9699 10240 116407 122880 51014875079 10000000000 45245962548280284454325923916)
    (Row.mk 116407 122880 58213 61440 51014875079 10000000000 22624803363405529011188835135)
    (Row.mk 58213 61440 7763 8192 51014875079 10000000000 3016883392222387772215713481)
    (Row.mk 7763 8192 7279 7680 12758057049 2500000000 2828555938616242250871789939)
    (Row.mk 7279 7680 116483 122880 12758057049 2500000000 45260539130388550447453959218)
    (Row.mk 116483 122880 19417 20480 12758057049 2500000000 7544030536821192045550983725) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
end
