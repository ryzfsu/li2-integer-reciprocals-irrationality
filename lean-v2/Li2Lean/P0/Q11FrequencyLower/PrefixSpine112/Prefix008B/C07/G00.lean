/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7709 5120 37007 24576 60905425457 10000000000 11659488237987629109393349106)
    (Row.mk 37007 24576 92527 61440 60905425457 10000000000 29150515314134808250141411330)
    (Row.mk 92527 61440 61691 40960 60905425457 10000000000 19434873352104155763380066756)
    (Row.mk 61691 40960 46273 30720 60892745773 10000000000 14577052368517149501375199080)
    (Row.mk 46273 30720 185111 122880 60892745773 10000000000 58311798881539908262037388563)
    (Row.mk 185111 122880 6171 4096 60892745773 10000000000 1943846275957609906742754136) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
end
