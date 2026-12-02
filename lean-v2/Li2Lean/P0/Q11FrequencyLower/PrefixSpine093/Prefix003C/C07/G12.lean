/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9661 10240 115951 122880 25437811729 5000000000 45158495647885255471380619537)
    (Row.mk 115951 122880 11597 12288 25437811729 5000000000 4516214035615969982683271848)
    (Row.mk 11597 12288 38663 40960 25437811729 5000000000 15055261680766674331170802840)
    (Row.mk 38663 40960 14501 15360 50893071413 10000000000 5646178713288947865809193605)
    (Row.mk 14501 15360 116027 122880 50893071413 10000000000 45173074348199735819077471995)
    (Row.mk 116027 122880 19341 20480 50893071413 10000000000 7529453161328306017288307617) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C07
end
