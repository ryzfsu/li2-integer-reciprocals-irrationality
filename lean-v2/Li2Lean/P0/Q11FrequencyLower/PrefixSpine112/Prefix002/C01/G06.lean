/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15199 20480 91213 122880 10534905103 2500000000 40392096654063285842782119993)
    (Row.mk 91213 122880 2851 3840 10534905103 2500000000 1262367983676618756876154682)
    (Row.mk 2851 3840 30417 40960 10534905103 2500000000 13466484756770150835816489082)
    (Row.mk 30417 40960 9127 12288 42162586213 10000000000 4040313303204769139756282214)
    (Row.mk 9127 12288 91289 122880 42162586213 10000000000 40406811762871962435138246896)
    (Row.mk 91289 122880 7609 10240 42162586213 10000000000 3367540871899309001554371684) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
end
