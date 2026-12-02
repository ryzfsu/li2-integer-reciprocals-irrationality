/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16843 10240 40427 24576 60442463787 10000000000 12304798270484600157247904873)
    (Row.mk 40427 24576 101077 61440 60442463787 10000000000 30763786123075610126326199651)
    (Row.mk 101077 61440 67391 40960 60442463787 10000000000 20510384377042015129791571264)
    (Row.mk 67391 40960 12637 7680 30222374203 5000000000 3845920875459312772047464943)
    (Row.mk 12637 7680 202211 122880 30222374203 5000000000 61538314874821624939735222313)
    (Row.mk 202211 122880 6741 4096 30222374203 5000000000 2051396524451514486263770873) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
end
