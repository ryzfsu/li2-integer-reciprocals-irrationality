/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31083 20480 186517 122880 60655957173 10000000000 58577386626945716652218143836)
    (Row.mk 186517 122880 23317 15360 60655957173 10000000000 7322621908554373427518091803)
    (Row.mk 23317 15360 12437 8192 60655957173 10000000000 3905637593318828995452330428)
    (Row.mk 12437 8192 93287 61440 60648693823 10000000000 29294076260494961401365650319)
    (Row.mk 93287 61440 186593 122880 60648693823 10000000000 58591741132059314186740931404)
    (Row.mk 186593 122880 15551 10240 60648693823 10000000000 4882944144416039314656694507) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
end
