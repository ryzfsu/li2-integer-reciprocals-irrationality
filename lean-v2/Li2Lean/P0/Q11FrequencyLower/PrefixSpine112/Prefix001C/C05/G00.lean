/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3567 5120 85627 122880 1990894267 500000000 39309144067093624537723065874)
    (Row.mk 85627 122880 42823 61440 1990894267 500000000 19656416182200150627366221772)
    (Row.mk 42823 61440 5711 8192 1990894267 500000000 2621101375210000068867660120)
    (Row.mk 5711 8192 21421 30720 39842309317 10000000000 9830052214588041719493877652)
    (Row.mk 21421 30720 85703 122880 39842309317 10000000000 39323897055016238166466058287)
    (Row.mk 85703 122880 14287 20480 39842309317 10000000000 6554597536358608441427838436) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
end
