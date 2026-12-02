/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 7007 4096 210229 122880 30434783991 5000000000 63048678756753221360294471861)
    (Row.mk 210229 122880 26281 15360 30434783991 5000000000 7881532006926677732130113751)
    (Row.mk 26281 15360 70089 40960 30434783991 5000000000 21018611115313333741679981660)
    (Row.mk 70089 40960 105143 61440 60873189323 10000000000 31529705314167171849123747747)
    (Row.mk 105143 61440 42061 24576 60873189323 10000000000 12612597580519566638677471925)
    (Row.mk 42061 24576 17527 10240 60873189323 10000000000 5255547097394321109170247489) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C06
end
