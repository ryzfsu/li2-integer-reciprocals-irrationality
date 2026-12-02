/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 213 160 163603 122880 12222724351 2000000000 54241513122638689677875797820)
    (Row.mk 163603 122880 81811 61440 12222724351 2000000000 27122557750501272360227416908)
    (Row.mk 81811 61440 54547 40960 12222724351 2000000000 18082905955531025373862692328)
    (Row.mk 54547 40960 8183 6144 15279945009 2500000000 2712616010970641416774371705)
    (Row.mk 8183 6144 163679 122880 15279945009 2500000000 54255922559464345131583706650)
    (Row.mk 163679 122880 27283 20480 15279945009 2500000000 9043254147791694932459982402) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
end
