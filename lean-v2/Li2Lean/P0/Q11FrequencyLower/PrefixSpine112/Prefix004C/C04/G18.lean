/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4309 4096 129289 122880 27317959659 5000000000 47711925644013435017171727415)
    (Row.mk 129289 122880 32327 30720 27317959659 5000000000 11928889009555913540497530433)
    (Row.mk 32327 30720 43109 40960 27317959659 5000000000 15906395471222132506764358804)
    (Row.mk 43109 40960 64673 61440 54650596497 10000000000 23861408385172974068308737744)
    (Row.mk 64673 61440 25873 24576 54650596497 10000000000 9545289421653317546038406403)
    (Row.mk 25873 24576 5391 5120 54650596497 10000000000 1988753226143024862310755571) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
end
