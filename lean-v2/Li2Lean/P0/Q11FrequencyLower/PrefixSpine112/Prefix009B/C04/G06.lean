/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33059 20480 198373 122880 30160854991 5000000000 60814799912523778872977763560)
    (Row.mk 198373 122880 24799 15360 30160854991 5000000000 7602297821251187547834241673)
    (Row.mk 24799 15360 66137 40960 30160854991 5000000000 20273988406144009605056548510)
    (Row.mk 66137 40960 19843 12288 30161525501 5000000000 6082554785779296564725506471)
    (Row.mk 19843 12288 198449 122880 30161525501 5000000000 60829130488093911974382971704)
    (Row.mk 198449 122880 16539 10240 30161525501 5000000000 5069392759111372375898619928) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
end
