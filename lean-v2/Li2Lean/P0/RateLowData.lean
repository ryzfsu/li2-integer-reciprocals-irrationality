/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.P0.RateLowSplit093.Structure
public import Li2Lean.P0.RateLowSplit093.ChunkAll

@[expose] public section

namespace Li2Lean.P0.Integerization

/-- Every one of the 756 low pieces is certified (kernel evaluation of the finite
rational check). -/
theorem p0LowData_ok :
    p0LowCellData.length = IntegerizationTables.lowPieces.length ∧
      (IntegerizationTables.lowPieces.zip p0LowCellData).all p0LowEntryOK = true := by
  refine ⟨p0LowData_length093, ?_⟩
  rw [p0LowData_zip093]
  exact (all_append_true093 batch000 (batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch000_ok (all_append_true093 batch001 (batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch001_ok (all_append_true093 batch002 (batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch002_ok (all_append_true093 batch003 (batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch003_ok (all_append_true093 batch004 (batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch004_ok (all_append_true093 batch005 (batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch005_ok (all_append_true093 batch006 (batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch006_ok (all_append_true093 batch007 (batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch007_ok (all_append_true093 batch008 (batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch008_ok (all_append_true093 batch009 (batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch009_ok (all_append_true093 batch010 (batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch010_ok (all_append_true093 batch011 (batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch011_ok (all_append_true093 batch012 (batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch012_ok (all_append_true093 batch013 (batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch013_ok (all_append_true093 batch014 (batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch014_ok (all_append_true093 batch015 (batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch015_ok (all_append_true093 batch016 (batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch016_ok (all_append_true093 batch017 (batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch017_ok (all_append_true093 batch018 (batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch018_ok (all_append_true093 batch019 (batch020 ++ batch021 ++ batch022 ++ batch023) p0LowEntryOK batch019_ok (all_append_true093 batch020 (batch021 ++ batch022 ++ batch023) p0LowEntryOK batch020_ok (all_append_true093 batch021 (batch022 ++ batch023) p0LowEntryOK batch021_ok (all_append_true093 batch022 (batch023) p0LowEntryOK batch022_ok batch023_ok)))))))))))))))))))))))

end Li2Lean.P0.Integerization

end
