/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3491 5120 83803 122880 39027974291 10000000000 38954909834329910803797657974)
    (Row.mk 83803 122880 41911 61440 39027974291 10000000000 19479300698815842473627917439)
    (Row.mk 41911 61440 27947 40960 39027974291 10000000000 12987430975484261321535298174)
    (Row.mk 27947 40960 4193 6144 9763226751 2500000000 1948299221040150383259299083)
    (Row.mk 4193 6144 83879 122880 9763226751 2500000000 38969675880692152053602502417)
    (Row.mk 83879 122880 13983 20480 9763226751 2500000000 6495561217688334888603107524) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C01
end
