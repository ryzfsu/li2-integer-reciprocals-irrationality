/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6151 5120 147643 122880 29363071423 5000000000 51210736072871549509247535602)
    (Row.mk 147643 122880 73831 61440 29363071423 5000000000 25607175076353305816205965758)
    (Row.mk 73831 61440 49227 40960 29363071423 5000000000 17072654739121267881521489487)
    (Row.mk 49227 40960 7385 6144 58736765063 10000000000 2561078913342316914088521831)
    (Row.mk 7385 6144 147719 122880 58736765063 10000000000 51225192301157427359945205207)
    (Row.mk 147719 122880 24623 20480 58736765063 10000000000 8538134386716713629198050863) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
end
