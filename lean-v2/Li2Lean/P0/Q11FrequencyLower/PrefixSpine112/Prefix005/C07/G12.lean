/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2297 2048 137839 122880 56702789701 10000000000 49343769511391650037903315711)
    (Row.mk 137839 122880 68929 61440 56702789701 10000000000 24673695936890162249635818866)
    (Row.mk 68929 61440 45959 40960 56702789701 10000000000 16450338073067487184073499573)
    (Row.mk 45959 40960 17237 15360 56715645913 10000000000 6169329568457724616808546704)
    (Row.mk 17237 15360 27583 24576 56715645913 10000000000 9871651771832413053920358710)
    (Row.mk 27583 24576 22989 20480 56715645913 10000000000 8226980192284500011249495051) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C07
end
