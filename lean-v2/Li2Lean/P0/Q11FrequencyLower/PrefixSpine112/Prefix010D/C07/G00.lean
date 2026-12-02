/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 9229 5120 44303 24576 30850209687 5000000000 13034441638522536049485731911)
    (Row.mk 44303 24576 110767 61440 30850209687 5000000000 32587890446560892018838413528)
    (Row.mk 110767 61440 73851 40960 30850209687 5000000000 21726451195422220652602668072)
    (Row.mk 73851 40960 55393 30720 12341016907 2000000000 16295731568012131228307234834)
    (Row.mk 55393 30720 221591 122880 12341016907 2000000000 65186498950468583541386017729)
    (Row.mk 221591 122880 7387 4096 12341016907 2000000000 2173002387384268273728001855) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C07
end
