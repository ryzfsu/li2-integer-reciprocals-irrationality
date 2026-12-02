/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16073 20480 96457 122880 44194042533 10000000000 41406306734373259426693852804)
    (Row.mk 96457 122880 24119 30720 44194042533 10000000000 10352494332845135875224897965)
    (Row.mk 24119 30720 6433 8192 44194042533 10000000000 2760909859978355850507406082)
    (Row.mk 6433 8192 48257 61440 44215739253 10000000000 20708659219632638021820621503)
    (Row.mk 48257 61440 96533 122880 44215739253 10000000000 41420988950157989440207638665)
    (Row.mk 96533 122880 4023 5120 44215739253 10000000000 1726027476348379427675446034) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
end
