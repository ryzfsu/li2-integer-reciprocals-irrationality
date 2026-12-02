/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root127TermsEq
public import Li2Lean.P0.CA.Pinned.ModelState12.Assemble.Root121Literal000
public import Li2Lean.P0.CA.Pinned.Root120CheckedGcdLiteral
public import Li2Lean.P0.CA.Pinned.ModelState12.Split384
public import Li2Lean.P0.CA.Pinned.ModelState12.Contour000

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.ModelState12
open Li2Lean.P0.CA.Pinned

/- Bounded structural bridges: each rfl opens at most eight cons entries. -/
private def root127_base_g000_h0 : List (ℚ × ℚ) := (Root127TermsEq.baseLiteral000 ++ [])
private theorem root127_base_g000_h0_eq : tail390 = root127_base_g000_h0 ++ tail388 := by rfl

private theorem root127_base_g000_eq : tail390 = Root127TermsEq.baseLiteral000 ++ tail388 := by
  simpa only [root127_base_g000_h0, Root127TermsEq.baseLiteral000, List.append_assoc, List.nil_append, List.append_nil] using root127_base_g000_h0_eq

private def root127_base_g001_h0 : List (ℚ × ℚ) := (Root127TermsEq.baseLiteral001 ++ [])
private theorem root127_base_g001_h0_eq : tail388 = root127_base_g001_h0 ++ tail386 := by rfl

private theorem root127_base_g001_eq : tail388 = Root127TermsEq.baseLiteral001 ++ tail386 := by
  simpa only [root127_base_g001_h0, Root127TermsEq.baseLiteral001, List.append_assoc, List.nil_append, List.append_nil] using root127_base_g001_h0_eq

private def root127_base_g002_h0 : List (ℚ × ℚ) := (Root127TermsEq.baseLiteral002 ++ [])
private theorem root127_base_g002_h0_eq : tail386 = root127_base_g002_h0 ++ tail384 := by rfl

private theorem root127_base_g002_eq : tail386 = Root127TermsEq.baseLiteral002 ++ tail384 := by
  simpa only [root127_base_g002_h0, Root127TermsEq.baseLiteral002, List.append_assoc, List.nil_append, List.append_nil] using root127_base_g002_h0_eq

private theorem root127_base_suffix_004 : tail386 = Root127TermsEq.baseLiteral002 ++ tail384 :=
  root127_base_g002_eq

private theorem root127_base_suffix_002 : tail388 = Root127TermsEq.baseLiteral001 ++ (Root127TermsEq.baseLiteral002 ++ tail384) :=
  root127_base_g001_eq.trans (congrArg (fun xs => Root127TermsEq.baseLiteral001 ++ xs) root127_base_suffix_004)

private theorem root127_base_suffix_000 : tail390 = Root127TermsEq.baseLiteral000 ++ (Root127TermsEq.baseLiteral001 ++ (Root127TermsEq.baseLiteral002 ++ tail384)) :=
  root127_base_g000_eq.trans (congrArg (fun xs => Root127TermsEq.baseLiteral000 ++ xs) root127_base_suffix_002)

private theorem root127_base_segment_eq : tail390 = Root127TermsEq.baseLiteral ++ tail384 := by
  simpa only [Root127TermsEq.baseLiteral, List.append_assoc, List.nil_append, List.append_nil] using root127_base_suffix_000

private def root127_pin_g000_h0 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral000 ++ (Root127TermsEq.pinLiteral001 ++ (Root127TermsEq.pinLiteral002 ++ (Root127TermsEq.pinLiteral003 ++ []))))
private theorem root127_pin_g000_h0_eq : tail384 = root127_pin_g000_h0 ++ tail376 := by rfl

private def root127_pin_g000_h1 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral004 ++ (Root127TermsEq.pinLiteral005 ++ (Root127TermsEq.pinLiteral006 ++ (Root127TermsEq.pinLiteral007 ++ []))))
private theorem root127_pin_g000_h1_eq : tail376 = root127_pin_g000_h1 ++ tail368 := by rfl

private theorem root127_pin_g000_eq : tail384 = Root127TermsEq.pinLiteralBlock000 ++ tail368 := by
  simpa only [root127_pin_g000_h0, root127_pin_g000_h1, Root127TermsEq.pinLiteralBlock000, List.append_assoc, List.nil_append, List.append_nil] using (root127_pin_g000_h0_eq.trans (congrArg (fun xs => root127_pin_g000_h0 ++ xs) root127_pin_g000_h1_eq))

private def root127_pin_g001_h0 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral008 ++ (Root127TermsEq.pinLiteral009 ++ (Root127TermsEq.pinLiteral010 ++ (Root127TermsEq.pinLiteral011 ++ []))))
private theorem root127_pin_g001_h0_eq : tail368 = root127_pin_g001_h0 ++ tail360 := by rfl

private def root127_pin_g001_h1 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral012 ++ (Root127TermsEq.pinLiteral013 ++ (Root127TermsEq.pinLiteral014 ++ (Root127TermsEq.pinLiteral015 ++ []))))
private theorem root127_pin_g001_h1_eq : tail360 = root127_pin_g001_h1 ++ tail352 := by rfl

private theorem root127_pin_g001_eq : tail368 = Root127TermsEq.pinLiteralBlock001 ++ tail352 := by
  simpa only [root127_pin_g001_h0, root127_pin_g001_h1, Root127TermsEq.pinLiteralBlock001, List.append_assoc, List.nil_append, List.append_nil] using (root127_pin_g001_h0_eq.trans (congrArg (fun xs => root127_pin_g001_h0 ++ xs) root127_pin_g001_h1_eq))

private def root127_pin_g002_h0 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral016 ++ (Root127TermsEq.pinLiteral017 ++ (Root127TermsEq.pinLiteral018 ++ (Root127TermsEq.pinLiteral019 ++ []))))
private theorem root127_pin_g002_h0_eq : tail352 = root127_pin_g002_h0 ++ tail344 := by rfl

private def root127_pin_g002_h1 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral020 ++ (Root127TermsEq.pinLiteral021 ++ (Root127TermsEq.pinLiteral022 ++ (Root127TermsEq.pinLiteral023 ++ []))))
private theorem root127_pin_g002_h1_eq : tail344 = root127_pin_g002_h1 ++ tail336 := by rfl

private theorem root127_pin_g002_eq : tail352 = Root127TermsEq.pinLiteralBlock002 ++ tail336 := by
  simpa only [root127_pin_g002_h0, root127_pin_g002_h1, Root127TermsEq.pinLiteralBlock002, List.append_assoc, List.nil_append, List.append_nil] using (root127_pin_g002_h0_eq.trans (congrArg (fun xs => root127_pin_g002_h0 ++ xs) root127_pin_g002_h1_eq))

private def root127_pin_g003_h0 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral024 ++ (Root127TermsEq.pinLiteral025 ++ (Root127TermsEq.pinLiteral026 ++ (Root127TermsEq.pinLiteral027 ++ []))))
private theorem root127_pin_g003_h0_eq : tail336 = root127_pin_g003_h0 ++ tail328 := by rfl

private def root127_pin_g003_h1 : List (ℚ × ℚ) := (Root127TermsEq.pinLiteral028 ++ (Root127TermsEq.pinLiteral029 ++ (Root127TermsEq.pinLiteral030 ++ (Root127TermsEq.pinLiteral031 ++ []))))
private theorem root127_pin_g003_h1_eq : tail328 = root127_pin_g003_h1 ++ tail320 := by rfl

private theorem root127_pin_g003_eq : tail336 = Root127TermsEq.pinLiteralBlock003 ++ tail320 := by
  simpa only [root127_pin_g003_h0, root127_pin_g003_h1, Root127TermsEq.pinLiteralBlock003, List.append_assoc, List.nil_append, List.append_nil] using (root127_pin_g003_h0_eq.trans (congrArg (fun xs => root127_pin_g003_h0 ++ xs) root127_pin_g003_h1_eq))

private theorem root127_pin_suffix_054 : tail336 = Root127TermsEq.pinLiteralBlock003 ++ tail320 :=
  root127_pin_g003_eq

private theorem root127_pin_suffix_038 : tail352 = Root127TermsEq.pinLiteralBlock002 ++ (Root127TermsEq.pinLiteralBlock003 ++ tail320) :=
  root127_pin_g002_eq.trans (congrArg (fun xs => Root127TermsEq.pinLiteralBlock002 ++ xs) root127_pin_suffix_054)

private theorem root127_pin_suffix_022 : tail368 = Root127TermsEq.pinLiteralBlock001 ++ (Root127TermsEq.pinLiteralBlock002 ++ (Root127TermsEq.pinLiteralBlock003 ++ tail320)) :=
  root127_pin_g001_eq.trans (congrArg (fun xs => Root127TermsEq.pinLiteralBlock001 ++ xs) root127_pin_suffix_038)

private theorem root127_pin_suffix_006 : tail384 = Root127TermsEq.pinLiteralBlock000 ++ (Root127TermsEq.pinLiteralBlock001 ++ (Root127TermsEq.pinLiteralBlock002 ++ (Root127TermsEq.pinLiteralBlock003 ++ tail320))) :=
  root127_pin_g000_eq.trans (congrArg (fun xs => Root127TermsEq.pinLiteralBlock000 ++ xs) root127_pin_suffix_022)

private theorem root127_pin_segment_eq : tail384 = Root127TermsEq.pinLiteral ++ tail320 := by
  simpa only [Root127TermsEq.pinLiteral, List.append_assoc, List.nil_append, List.append_nil] using root127_pin_suffix_006

private def root127_freq_g000_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral000 ++ (Root127TermsEq.freqLiteral001 ++ (Root127TermsEq.freqLiteral002 ++ (Root127TermsEq.freqLiteral003 ++ []))))
private theorem root127_freq_g000_h0_eq : tail320 = root127_freq_g000_h0 ++ tail312 := by rfl

private def root127_freq_g000_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral004 ++ (Root127TermsEq.freqLiteral005 ++ (Root127TermsEq.freqLiteral006 ++ (Root127TermsEq.freqLiteral007 ++ []))))
private theorem root127_freq_g000_h1_eq : tail312 = root127_freq_g000_h1 ++ tail304 := by rfl

private theorem root127_freq_g000_eq : tail320 = Root127TermsEq.freqLiteralBlock000 ++ tail304 := by
  simpa only [root127_freq_g000_h0, root127_freq_g000_h1, Root127TermsEq.freqLiteralBlock000, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g000_h0_eq.trans (congrArg (fun xs => root127_freq_g000_h0 ++ xs) root127_freq_g000_h1_eq))

private def root127_freq_g001_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral008 ++ (Root127TermsEq.freqLiteral009 ++ (Root127TermsEq.freqLiteral010 ++ (Root127TermsEq.freqLiteral011 ++ []))))
private theorem root127_freq_g001_h0_eq : tail304 = root127_freq_g001_h0 ++ tail296 := by rfl

private def root127_freq_g001_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral012 ++ (Root127TermsEq.freqLiteral013 ++ (Root127TermsEq.freqLiteral014 ++ (Root127TermsEq.freqLiteral015 ++ []))))
private theorem root127_freq_g001_h1_eq : tail296 = root127_freq_g001_h1 ++ tail288 := by rfl

private theorem root127_freq_g001_eq : tail304 = Root127TermsEq.freqLiteralBlock001 ++ tail288 := by
  simpa only [root127_freq_g001_h0, root127_freq_g001_h1, Root127TermsEq.freqLiteralBlock001, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g001_h0_eq.trans (congrArg (fun xs => root127_freq_g001_h0 ++ xs) root127_freq_g001_h1_eq))

private def root127_freq_g002_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral016 ++ (Root127TermsEq.freqLiteral017 ++ (Root127TermsEq.freqLiteral018 ++ (Root127TermsEq.freqLiteral019 ++ []))))
private theorem root127_freq_g002_h0_eq : tail288 = root127_freq_g002_h0 ++ tail280 := by rfl

private def root127_freq_g002_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral020 ++ (Root127TermsEq.freqLiteral021 ++ (Root127TermsEq.freqLiteral022 ++ (Root127TermsEq.freqLiteral023 ++ []))))
private theorem root127_freq_g002_h1_eq : tail280 = root127_freq_g002_h1 ++ tail272 := by rfl

private theorem root127_freq_g002_eq : tail288 = Root127TermsEq.freqLiteralBlock002 ++ tail272 := by
  simpa only [root127_freq_g002_h0, root127_freq_g002_h1, Root127TermsEq.freqLiteralBlock002, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g002_h0_eq.trans (congrArg (fun xs => root127_freq_g002_h0 ++ xs) root127_freq_g002_h1_eq))

private def root127_freq_g003_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral024 ++ (Root127TermsEq.freqLiteral025 ++ (Root127TermsEq.freqLiteral026 ++ (Root127TermsEq.freqLiteral027 ++ []))))
private theorem root127_freq_g003_h0_eq : tail272 = root127_freq_g003_h0 ++ tail264 := by rfl

private def root127_freq_g003_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral028 ++ (Root127TermsEq.freqLiteral029 ++ (Root127TermsEq.freqLiteral030 ++ (Root127TermsEq.freqLiteral031 ++ []))))
private theorem root127_freq_g003_h1_eq : tail264 = root127_freq_g003_h1 ++ tail256 := by rfl

private theorem root127_freq_g003_eq : tail272 = Root127TermsEq.freqLiteralBlock003 ++ tail256 := by
  simpa only [root127_freq_g003_h0, root127_freq_g003_h1, Root127TermsEq.freqLiteralBlock003, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g003_h0_eq.trans (congrArg (fun xs => root127_freq_g003_h0 ++ xs) root127_freq_g003_h1_eq))

private def root127_freq_g004_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral032 ++ (Root127TermsEq.freqLiteral033 ++ (Root127TermsEq.freqLiteral034 ++ (Root127TermsEq.freqLiteral035 ++ []))))
private theorem root127_freq_g004_h0_eq : tail256 = root127_freq_g004_h0 ++ tail248 := by rfl

private def root127_freq_g004_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral036 ++ (Root127TermsEq.freqLiteral037 ++ (Root127TermsEq.freqLiteral038 ++ (Root127TermsEq.freqLiteral039 ++ []))))
private theorem root127_freq_g004_h1_eq : tail248 = root127_freq_g004_h1 ++ tail240 := by rfl

private theorem root127_freq_g004_eq : tail256 = Root127TermsEq.freqLiteralBlock004 ++ tail240 := by
  simpa only [root127_freq_g004_h0, root127_freq_g004_h1, Root127TermsEq.freqLiteralBlock004, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g004_h0_eq.trans (congrArg (fun xs => root127_freq_g004_h0 ++ xs) root127_freq_g004_h1_eq))

private def root127_freq_g005_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral040 ++ (Root127TermsEq.freqLiteral041 ++ (Root127TermsEq.freqLiteral042 ++ (Root127TermsEq.freqLiteral043 ++ []))))
private theorem root127_freq_g005_h0_eq : tail240 = root127_freq_g005_h0 ++ tail232 := by rfl

private def root127_freq_g005_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral044 ++ (Root127TermsEq.freqLiteral045 ++ (Root127TermsEq.freqLiteral046 ++ (Root127TermsEq.freqLiteral047 ++ []))))
private theorem root127_freq_g005_h1_eq : tail232 = root127_freq_g005_h1 ++ tail224 := by rfl

private theorem root127_freq_g005_eq : tail240 = Root127TermsEq.freqLiteralBlock005 ++ tail224 := by
  simpa only [root127_freq_g005_h0, root127_freq_g005_h1, Root127TermsEq.freqLiteralBlock005, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g005_h0_eq.trans (congrArg (fun xs => root127_freq_g005_h0 ++ xs) root127_freq_g005_h1_eq))

private def root127_freq_g006_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral048 ++ (Root127TermsEq.freqLiteral049 ++ (Root127TermsEq.freqLiteral050 ++ (Root127TermsEq.freqLiteral051 ++ []))))
private theorem root127_freq_g006_h0_eq : tail224 = root127_freq_g006_h0 ++ tail216 := by rfl

private def root127_freq_g006_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral052 ++ (Root127TermsEq.freqLiteral053 ++ (Root127TermsEq.freqLiteral054 ++ (Root127TermsEq.freqLiteral055 ++ []))))
private theorem root127_freq_g006_h1_eq : tail216 = root127_freq_g006_h1 ++ tail208 := by rfl

private theorem root127_freq_g006_eq : tail224 = Root127TermsEq.freqLiteralBlock006 ++ tail208 := by
  simpa only [root127_freq_g006_h0, root127_freq_g006_h1, Root127TermsEq.freqLiteralBlock006, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g006_h0_eq.trans (congrArg (fun xs => root127_freq_g006_h0 ++ xs) root127_freq_g006_h1_eq))

private def root127_freq_g007_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral056 ++ (Root127TermsEq.freqLiteral057 ++ (Root127TermsEq.freqLiteral058 ++ (Root127TermsEq.freqLiteral059 ++ []))))
private theorem root127_freq_g007_h0_eq : tail208 = root127_freq_g007_h0 ++ tail200 := by rfl

private def root127_freq_g007_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral060 ++ (Root127TermsEq.freqLiteral061 ++ (Root127TermsEq.freqLiteral062 ++ (Root127TermsEq.freqLiteral063 ++ []))))
private theorem root127_freq_g007_h1_eq : tail200 = root127_freq_g007_h1 ++ tail192 := by rfl

private theorem root127_freq_g007_eq : tail208 = Root127TermsEq.freqLiteralBlock007 ++ tail192 := by
  simpa only [root127_freq_g007_h0, root127_freq_g007_h1, Root127TermsEq.freqLiteralBlock007, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g007_h0_eq.trans (congrArg (fun xs => root127_freq_g007_h0 ++ xs) root127_freq_g007_h1_eq))

private def root127_freq_g008_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral064 ++ (Root127TermsEq.freqLiteral065 ++ (Root127TermsEq.freqLiteral066 ++ (Root127TermsEq.freqLiteral067 ++ []))))
private theorem root127_freq_g008_h0_eq : tail192 = root127_freq_g008_h0 ++ tail184 := by rfl

private def root127_freq_g008_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral068 ++ (Root127TermsEq.freqLiteral069 ++ (Root127TermsEq.freqLiteral070 ++ (Root127TermsEq.freqLiteral071 ++ []))))
private theorem root127_freq_g008_h1_eq : tail184 = root127_freq_g008_h1 ++ tail176 := by rfl

private theorem root127_freq_g008_eq : tail192 = Root127TermsEq.freqLiteralBlock008 ++ tail176 := by
  simpa only [root127_freq_g008_h0, root127_freq_g008_h1, Root127TermsEq.freqLiteralBlock008, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g008_h0_eq.trans (congrArg (fun xs => root127_freq_g008_h0 ++ xs) root127_freq_g008_h1_eq))

private def root127_freq_g009_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral072 ++ (Root127TermsEq.freqLiteral073 ++ (Root127TermsEq.freqLiteral074 ++ (Root127TermsEq.freqLiteral075 ++ []))))
private theorem root127_freq_g009_h0_eq : tail176 = root127_freq_g009_h0 ++ tail168 := by rfl

private def root127_freq_g009_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral076 ++ (Root127TermsEq.freqLiteral077 ++ (Root127TermsEq.freqLiteral078 ++ (Root127TermsEq.freqLiteral079 ++ []))))
private theorem root127_freq_g009_h1_eq : tail168 = root127_freq_g009_h1 ++ tail160 := by rfl

private theorem root127_freq_g009_eq : tail176 = Root127TermsEq.freqLiteralBlock009 ++ tail160 := by
  simpa only [root127_freq_g009_h0, root127_freq_g009_h1, Root127TermsEq.freqLiteralBlock009, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g009_h0_eq.trans (congrArg (fun xs => root127_freq_g009_h0 ++ xs) root127_freq_g009_h1_eq))

private def root127_freq_g010_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral080 ++ (Root127TermsEq.freqLiteral081 ++ (Root127TermsEq.freqLiteral082 ++ (Root127TermsEq.freqLiteral083 ++ []))))
private theorem root127_freq_g010_h0_eq : tail160 = root127_freq_g010_h0 ++ tail152 := by rfl

private def root127_freq_g010_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral084 ++ (Root127TermsEq.freqLiteral085 ++ (Root127TermsEq.freqLiteral086 ++ (Root127TermsEq.freqLiteral087 ++ []))))
private theorem root127_freq_g010_h1_eq : tail152 = root127_freq_g010_h1 ++ tail144 := by rfl

private theorem root127_freq_g010_eq : tail160 = Root127TermsEq.freqLiteralBlock010 ++ tail144 := by
  simpa only [root127_freq_g010_h0, root127_freq_g010_h1, Root127TermsEq.freqLiteralBlock010, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g010_h0_eq.trans (congrArg (fun xs => root127_freq_g010_h0 ++ xs) root127_freq_g010_h1_eq))

private def root127_freq_g011_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral088 ++ (Root127TermsEq.freqLiteral089 ++ (Root127TermsEq.freqLiteral090 ++ (Root127TermsEq.freqLiteral091 ++ []))))
private theorem root127_freq_g011_h0_eq : tail144 = root127_freq_g011_h0 ++ tail136 := by rfl

private def root127_freq_g011_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral092 ++ (Root127TermsEq.freqLiteral093 ++ (Root127TermsEq.freqLiteral094 ++ (Root127TermsEq.freqLiteral095 ++ []))))
private theorem root127_freq_g011_h1_eq : tail136 = root127_freq_g011_h1 ++ tail128 := by rfl

private theorem root127_freq_g011_eq : tail144 = Root127TermsEq.freqLiteralBlock011 ++ tail128 := by
  simpa only [root127_freq_g011_h0, root127_freq_g011_h1, Root127TermsEq.freqLiteralBlock011, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g011_h0_eq.trans (congrArg (fun xs => root127_freq_g011_h0 ++ xs) root127_freq_g011_h1_eq))

private def root127_freq_g012_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral096 ++ (Root127TermsEq.freqLiteral097 ++ (Root127TermsEq.freqLiteral098 ++ (Root127TermsEq.freqLiteral099 ++ []))))
private theorem root127_freq_g012_h0_eq : tail128 = root127_freq_g012_h0 ++ tail120 := by rfl

private def root127_freq_g012_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral100 ++ (Root127TermsEq.freqLiteral101 ++ (Root127TermsEq.freqLiteral102 ++ (Root127TermsEq.freqLiteral103 ++ []))))
private theorem root127_freq_g012_h1_eq : tail120 = root127_freq_g012_h1 ++ tail112 := by rfl

private theorem root127_freq_g012_eq : tail128 = Root127TermsEq.freqLiteralBlock012 ++ tail112 := by
  simpa only [root127_freq_g012_h0, root127_freq_g012_h1, Root127TermsEq.freqLiteralBlock012, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g012_h0_eq.trans (congrArg (fun xs => root127_freq_g012_h0 ++ xs) root127_freq_g012_h1_eq))

private def root127_freq_g013_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral104 ++ (Root127TermsEq.freqLiteral105 ++ (Root127TermsEq.freqLiteral106 ++ (Root127TermsEq.freqLiteral107 ++ []))))
private theorem root127_freq_g013_h0_eq : tail112 = root127_freq_g013_h0 ++ tail104 := by rfl

private def root127_freq_g013_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral108 ++ (Root127TermsEq.freqLiteral109 ++ (Root127TermsEq.freqLiteral110 ++ (Root127TermsEq.freqLiteral111 ++ []))))
private theorem root127_freq_g013_h1_eq : tail104 = root127_freq_g013_h1 ++ tail096 := by rfl

private theorem root127_freq_g013_eq : tail112 = Root127TermsEq.freqLiteralBlock013 ++ tail096 := by
  simpa only [root127_freq_g013_h0, root127_freq_g013_h1, Root127TermsEq.freqLiteralBlock013, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g013_h0_eq.trans (congrArg (fun xs => root127_freq_g013_h0 ++ xs) root127_freq_g013_h1_eq))

private def root127_freq_g014_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral112 ++ (Root127TermsEq.freqLiteral113 ++ (Root127TermsEq.freqLiteral114 ++ (Root127TermsEq.freqLiteral115 ++ []))))
private theorem root127_freq_g014_h0_eq : tail096 = root127_freq_g014_h0 ++ tail088 := by rfl

private def root127_freq_g014_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral116 ++ (Root127TermsEq.freqLiteral117 ++ (Root127TermsEq.freqLiteral118 ++ (Root127TermsEq.freqLiteral119 ++ []))))
private theorem root127_freq_g014_h1_eq : tail088 = root127_freq_g014_h1 ++ tail080 := by rfl

private theorem root127_freq_g014_eq : tail096 = Root127TermsEq.freqLiteralBlock014 ++ tail080 := by
  simpa only [root127_freq_g014_h0, root127_freq_g014_h1, Root127TermsEq.freqLiteralBlock014, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g014_h0_eq.trans (congrArg (fun xs => root127_freq_g014_h0 ++ xs) root127_freq_g014_h1_eq))

private def root127_freq_g015_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral120 ++ (Root127TermsEq.freqLiteral121 ++ (Root127TermsEq.freqLiteral122 ++ (Root127TermsEq.freqLiteral123 ++ []))))
private theorem root127_freq_g015_h0_eq : tail080 = root127_freq_g015_h0 ++ tail072 := by rfl

private def root127_freq_g015_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral124 ++ (Root127TermsEq.freqLiteral125 ++ (Root127TermsEq.freqLiteral126 ++ (Root127TermsEq.freqLiteral127 ++ []))))
private theorem root127_freq_g015_h1_eq : tail072 = root127_freq_g015_h1 ++ tail064 := by rfl

private theorem root127_freq_g015_eq : tail080 = Root127TermsEq.freqLiteralBlock015 ++ tail064 := by
  simpa only [root127_freq_g015_h0, root127_freq_g015_h1, Root127TermsEq.freqLiteralBlock015, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g015_h0_eq.trans (congrArg (fun xs => root127_freq_g015_h0 ++ xs) root127_freq_g015_h1_eq))

private def root127_freq_g016_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral128 ++ (Root127TermsEq.freqLiteral129 ++ (Root127TermsEq.freqLiteral130 ++ (Root127TermsEq.freqLiteral131 ++ []))))
private theorem root127_freq_g016_h0_eq : tail064 = root127_freq_g016_h0 ++ tail056 := by rfl

private def root127_freq_g016_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral132 ++ (Root127TermsEq.freqLiteral133 ++ (Root127TermsEq.freqLiteral134 ++ (Root127TermsEq.freqLiteral135 ++ []))))
private theorem root127_freq_g016_h1_eq : tail056 = root127_freq_g016_h1 ++ tail048 := by rfl

private theorem root127_freq_g016_eq : tail064 = Root127TermsEq.freqLiteralBlock016 ++ tail048 := by
  simpa only [root127_freq_g016_h0, root127_freq_g016_h1, Root127TermsEq.freqLiteralBlock016, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g016_h0_eq.trans (congrArg (fun xs => root127_freq_g016_h0 ++ xs) root127_freq_g016_h1_eq))

private def root127_freq_g017_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral136 ++ (Root127TermsEq.freqLiteral137 ++ (Root127TermsEq.freqLiteral138 ++ (Root127TermsEq.freqLiteral139 ++ []))))
private theorem root127_freq_g017_h0_eq : tail048 = root127_freq_g017_h0 ++ tail040 := by rfl

private def root127_freq_g017_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral140 ++ (Root127TermsEq.freqLiteral141 ++ (Root127TermsEq.freqLiteral142 ++ (Root127TermsEq.freqLiteral143 ++ []))))
private theorem root127_freq_g017_h1_eq : tail040 = root127_freq_g017_h1 ++ tail032 := by rfl

private theorem root127_freq_g017_eq : tail048 = Root127TermsEq.freqLiteralBlock017 ++ tail032 := by
  simpa only [root127_freq_g017_h0, root127_freq_g017_h1, Root127TermsEq.freqLiteralBlock017, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g017_h0_eq.trans (congrArg (fun xs => root127_freq_g017_h0 ++ xs) root127_freq_g017_h1_eq))

private def root127_freq_g018_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral144 ++ (Root127TermsEq.freqLiteral145 ++ (Root127TermsEq.freqLiteral146 ++ (Root127TermsEq.freqLiteral147 ++ []))))
private theorem root127_freq_g018_h0_eq : tail032 = root127_freq_g018_h0 ++ tail024 := by rfl

private def root127_freq_g018_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral148 ++ (Root127TermsEq.freqLiteral149 ++ (Root127TermsEq.freqLiteral150 ++ (Root127TermsEq.freqLiteral151 ++ []))))
private theorem root127_freq_g018_h1_eq : tail024 = root127_freq_g018_h1 ++ tail016 := by rfl

private theorem root127_freq_g018_eq : tail032 = Root127TermsEq.freqLiteralBlock018 ++ tail016 := by
  simpa only [root127_freq_g018_h0, root127_freq_g018_h1, Root127TermsEq.freqLiteralBlock018, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g018_h0_eq.trans (congrArg (fun xs => root127_freq_g018_h0 ++ xs) root127_freq_g018_h1_eq))

private def root127_freq_g019_h0 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral152 ++ (Root127TermsEq.freqLiteral153 ++ (Root127TermsEq.freqLiteral154 ++ (Root127TermsEq.freqLiteral155 ++ []))))
private theorem root127_freq_g019_h0_eq : tail016 = root127_freq_g019_h0 ++ tail008 := by rfl

private def root127_freq_g019_h1 : List (ℚ × ℚ) := (Root127TermsEq.freqLiteral156 ++ (Root127TermsEq.freqLiteral157 ++ (Root127TermsEq.freqLiteral158 ++ (Root127TermsEq.freqLiteral159 ++ []))))
private theorem root127_freq_g019_h1_eq : tail008 = root127_freq_g019_h1 ++ tail000 := by rfl

private theorem root127_freq_g019_eq : tail016 = Root127TermsEq.freqLiteralBlock019 ++ tail000 := by
  simpa only [root127_freq_g019_h0, root127_freq_g019_h1, Root127TermsEq.freqLiteralBlock019, List.append_assoc, List.nil_append, List.append_nil] using (root127_freq_g019_h0_eq.trans (congrArg (fun xs => root127_freq_g019_h0 ++ xs) root127_freq_g019_h1_eq))

private theorem root127_freq_suffix_374 : tail016 = Root127TermsEq.freqLiteralBlock019 ++ tail000 :=
  root127_freq_g019_eq

private theorem root127_freq_suffix_358 : tail032 = Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000) :=
  root127_freq_g018_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock018 ++ xs) root127_freq_suffix_374)

private theorem root127_freq_suffix_342 : tail048 = Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)) :=
  root127_freq_g017_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock017 ++ xs) root127_freq_suffix_358)

private theorem root127_freq_suffix_326 : tail064 = Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))) :=
  root127_freq_g016_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock016 ++ xs) root127_freq_suffix_342)

private theorem root127_freq_suffix_310 : tail080 = Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))) :=
  root127_freq_g015_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock015 ++ xs) root127_freq_suffix_326)

private theorem root127_freq_suffix_294 : tail096 = Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))) :=
  root127_freq_g014_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock014 ++ xs) root127_freq_suffix_310)

private theorem root127_freq_suffix_278 : tail112 = Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))))) :=
  root127_freq_g013_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock013 ++ xs) root127_freq_suffix_294)

private theorem root127_freq_suffix_262 : tail128 = Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))))) :=
  root127_freq_g012_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock012 ++ xs) root127_freq_suffix_278)

private theorem root127_freq_suffix_246 : tail144 = Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))))))) :=
  root127_freq_g011_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock011 ++ xs) root127_freq_suffix_262)

private theorem root127_freq_suffix_230 : tail160 = Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))))))) :=
  root127_freq_g010_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock010 ++ xs) root127_freq_suffix_246)

private theorem root127_freq_suffix_214 : tail176 = Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))))))))) :=
  root127_freq_g009_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock009 ++ xs) root127_freq_suffix_230)

private theorem root127_freq_suffix_198 : tail192 = Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))))))))) :=
  root127_freq_g008_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock008 ++ xs) root127_freq_suffix_214)

private theorem root127_freq_suffix_182 : tail208 = Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))))))))))) :=
  root127_freq_g007_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock007 ++ xs) root127_freq_suffix_198)

private theorem root127_freq_suffix_166 : tail224 = Root127TermsEq.freqLiteralBlock006 ++ (Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))))))))))) :=
  root127_freq_g006_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock006 ++ xs) root127_freq_suffix_182)

private theorem root127_freq_suffix_150 : tail240 = Root127TermsEq.freqLiteralBlock005 ++ (Root127TermsEq.freqLiteralBlock006 ++ (Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))))))))))))) :=
  root127_freq_g005_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock005 ++ xs) root127_freq_suffix_166)

private theorem root127_freq_suffix_134 : tail256 = Root127TermsEq.freqLiteralBlock004 ++ (Root127TermsEq.freqLiteralBlock005 ++ (Root127TermsEq.freqLiteralBlock006 ++ (Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))))))))))))) :=
  root127_freq_g004_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock004 ++ xs) root127_freq_suffix_150)

private theorem root127_freq_suffix_118 : tail272 = Root127TermsEq.freqLiteralBlock003 ++ (Root127TermsEq.freqLiteralBlock004 ++ (Root127TermsEq.freqLiteralBlock005 ++ (Root127TermsEq.freqLiteralBlock006 ++ (Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))))))))))))))) :=
  root127_freq_g003_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock003 ++ xs) root127_freq_suffix_134)

private theorem root127_freq_suffix_102 : tail288 = Root127TermsEq.freqLiteralBlock002 ++ (Root127TermsEq.freqLiteralBlock003 ++ (Root127TermsEq.freqLiteralBlock004 ++ (Root127TermsEq.freqLiteralBlock005 ++ (Root127TermsEq.freqLiteralBlock006 ++ (Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))))))))))))))) :=
  root127_freq_g002_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock002 ++ xs) root127_freq_suffix_118)

private theorem root127_freq_suffix_086 : tail304 = Root127TermsEq.freqLiteralBlock001 ++ (Root127TermsEq.freqLiteralBlock002 ++ (Root127TermsEq.freqLiteralBlock003 ++ (Root127TermsEq.freqLiteralBlock004 ++ (Root127TermsEq.freqLiteralBlock005 ++ (Root127TermsEq.freqLiteralBlock006 ++ (Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000)))))))))))))))))) :=
  root127_freq_g001_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock001 ++ xs) root127_freq_suffix_102)

private theorem root127_freq_suffix_070 : tail320 = Root127TermsEq.freqLiteralBlock000 ++ (Root127TermsEq.freqLiteralBlock001 ++ (Root127TermsEq.freqLiteralBlock002 ++ (Root127TermsEq.freqLiteralBlock003 ++ (Root127TermsEq.freqLiteralBlock004 ++ (Root127TermsEq.freqLiteralBlock005 ++ (Root127TermsEq.freqLiteralBlock006 ++ (Root127TermsEq.freqLiteralBlock007 ++ (Root127TermsEq.freqLiteralBlock008 ++ (Root127TermsEq.freqLiteralBlock009 ++ (Root127TermsEq.freqLiteralBlock010 ++ (Root127TermsEq.freqLiteralBlock011 ++ (Root127TermsEq.freqLiteralBlock012 ++ (Root127TermsEq.freqLiteralBlock013 ++ (Root127TermsEq.freqLiteralBlock014 ++ (Root127TermsEq.freqLiteralBlock015 ++ (Root127TermsEq.freqLiteralBlock016 ++ (Root127TermsEq.freqLiteralBlock017 ++ (Root127TermsEq.freqLiteralBlock018 ++ (Root127TermsEq.freqLiteralBlock019 ++ tail000))))))))))))))))))) :=
  root127_freq_g000_eq.trans (congrArg (fun xs => Root127TermsEq.freqLiteralBlock000 ++ xs) root127_freq_suffix_086)

private theorem root127_freq_segment_eq : tail320 = Root127TermsEq.freqLiteral ++ tail000 := by
  simpa only [Root127TermsEq.freqLiteral, List.append_assoc, List.nil_append, List.append_nil] using root127_freq_suffix_070

private theorem root127_tail_eq : tail390 = Root127TermsEq.literalTerms := by
  have h := root127_base_segment_eq.trans
    (congrArg (fun xs => Root127TermsEq.baseLiteral ++ xs)
      (root127_pin_segment_eq.trans
        (congrArg (fun xs => Root127TermsEq.pinLiteral ++ xs) root127_freq_segment_eq)))
  simpa only [tail000, Root127TermsEq.literalTerms, List.append_assoc, List.append_nil] using h

theorem terms_eq : wetaTerms = tail390 :=
  Root127TermsEq.wetaTerms_eq.trans root127_tail_eq.symm

theorem split_eq : chunkSplit 12 = s390 := by
  unfold chunkSplit
  rw [terms_eq]
  exact se390

def linear : Model := ⟨[⟨(-28419034402957757686106516979785239329 / 64000000000000000000000000000000000000 : ℚ), (-3552379300369719710763314622473154911 / 8000000000000000000000000000000000000 : ℚ)⟩, ⟨(-693147180559945309417232121458176569 / 1000000000000000000000000000000000000 : ℚ), (-86643397569993163677154015182272071 / 125000000000000000000000000000000000 : ℚ)⟩], (0 / 1 : ℚ)⟩





private def root120_checked_linear : Model := ⟨[⟨root120_checked_linear_q000, root120_checked_linear_q001⟩, ⟨root120_checked_linear_q002, root120_checked_linear_q003⟩], root120_checked_linear_q004⟩
private theorem root120_checked_linear_eq : root120_checked_linear = linear := by
  simp only [root120_checked_linear, linear, root120_checked_linear_q000_eq, root120_checked_linear_q001_eq, root120_checked_linear_q002_eq, root120_checked_linear_q003_eq, root120_checked_linear_q004_eq]

theorem linear_eq : linModel (chunkX0 12) = linear := by
  rw [← root120_checked_linear_eq]
  decide +kernel

def constant : Model := ⟨[⟨(-2407097923981640051957297729582491741138246507368188755009222175569 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ), (-2407097923981640051957297546935746495790517640345873850888007251443 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ)⟩], (0 / 1 : ℚ)⟩



private def root120_checked_constant : Model := ⟨[⟨root120_checked_constant_q000, root120_checked_constant_q001⟩], root120_checked_constant_q002⟩
private theorem root120_checked_constant_eq : root120_checked_constant = constant := by
  simp only [root120_checked_constant, constant, root120_checked_constant_q000_eq, root120_checked_constant_q001_eq, root120_checked_constant_q002_eq]

theorem constant_eq : constModel = constant := by
  rw [← root120_checked_constant_eq]
  decide +kernel

def addContour : Model := ⟨[⟨(-658110035568835844784090920818385098589 / 340282366920938463463374607431768211456 : ℚ), (-658110035558086814514204037553388191323 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(68169086426474760903699398046678722597 / 340282366920938463463374607431768211456 : ℚ), (17042271608422258832176843855473994047 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(30766293262674852597881057153442966145 / 340282366920938463463374607431768211456 : ℚ), (30766293262675941177148577472041586621 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2889103356134252740425793997855628743587 / 170141183460469231731687303715884105728 : ℚ), (2889103356134253199201809700181451492259 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-2498134206180059514747733941358601117565 / 170141183460469231731687303715884105728 : ℚ), (-624533551545014769924622985375842769523 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(239153457441761974225754755849467314362167 / 170141183460469231731687303715884105728 : ℚ), (478306914883523949331673012464315206824131 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-265328189448747781959134952639512012223945 / 170141183460469231731687303715884105728 : ℚ), (-265328189448747781495411020148927001153235 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(90383786428589155476773019673316148932229763 / 340282366920938463463374607431768211456 : ℚ), (90383786428589155477778221272092182200633211 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-28449696554939600538692592567566685437563005 / 85070591730234615865843651857942052864 : ℚ), (-113798786219758402153658190877158885020916373 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(23079382869049064066815585504791816113400296663 / 340282366920938463463374607431768211456 : ℚ), (23079382869049064066816835589882105335613074861 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7766192022766866924298498696274304143468227881 / 85070591730234615865843651857942052864 : ℚ), (-31064768091067467697192572129084700188542682161 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3394580797812397644614369443508508921875634777489 / 170141183460469231731687303715884105728 : ℚ), (1697290398906198822307185130605675451905216150069 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-4762251024452042790458275355123931391792735460933 / 170141183460469231731687303715884105728 : ℚ), (-9524502048904085580916548814609054545474762694759 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1084673541358836483799849774690812095425592771402415 / 170141183460469231731687303715884105728 : ℚ), (2169347082717672967599699551594272604731300591848361 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3130891465764087162728130707745035667173209110977869 / 340282366920938463463374607431768211456 : ℚ), (-782722866441021790682032676286747384766563561820657 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(732307780099041676873180309639301013354454066755894753 / 340282366920938463463374607431768211456 : ℚ), (366153890049520838436590154821183615304424796173126947 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-67436322860822887688468568867891382144200344545754295 / 21267647932558653966460912964485513216 : ℚ), (-539490582886583101507748550941313602196971494376602967 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(64293547473257274902675564078929290183338071240208352607 / 85070591730234615865843651857942052864 : ℚ), (257174189893029099610702256315721486710347517555503435799 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-192471418376039404235119412562967994296056977234813610793 / 170141183460469231731687303715884105728 : ℚ), (-384942836752078808470238825125930822285898245930261278295 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(442076535113547372227709567233157626593043744463265487468069 / 85070591730234615865843651857942052864 : ℚ), (221038267556773686113854783616578814070143493491530276545567 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-14344682136095831016954436334835 / 340282366920938463463374607431768211456 : ℚ), (-7172337350712686323952734784457 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3050089575014973894111875791265 / 340282366920938463463374607431768211456 : ℚ), (-3050080621533375548422927343215 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(959128271012431421854861735369 / 170141183460469231731687303715884105728 : ℚ), (1918267349062910555467870039541 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-817798251533730092991382658863 / 340282366920938463463374607431768211456 : ℚ), (-408892590257027728195354227159 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2637163814491319945528527936207 / 42535295865117307932921825928971026432 : ℚ), (21097326353349129780693310279367 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-23020818937826445152397289888615 / 85070591730234615865843651857942052864 : ℚ), (-92083256536950998236624950220371 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(361760574215256732338257291510531 / 340282366920938463463374607431768211456 : ℚ), (361760597532666381215484720418401 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-590044889659413596166763851814045 / 170141183460469231731687303715884105728 : ℚ), (-18438902360602430055201516660053 / 5316911983139663491615228241121378304 : ℚ)⟩, ⟨(409629544483133547215767625597201 / 42535295865117307932921825928971026432 : ℚ), (3277036389852948701893035285524081 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-244287947594862157896515301083897 / 10633823966279326983230456482242756608 : ℚ), (-61071986583379904476235610026941 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(2012810013616743933051355697637277 / 42535295865117307932921825928971026432 : ℚ), (8051240077881958567856719358024941 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3589747951223598267780810046104117 / 42535295865117307932921825928971026432 : ℚ), (-28717983557352414945631063873927395 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(44346413398098062624611079897653705 / 340282366920938463463374607431768211456 : ℚ), (11086603363502231593935914508291403 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-59144716312325697398655398223065751 / 340282366920938463463374607431768211456 : ℚ), (-29572358128155354585301312700406535 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16934931560987483086064870365485835 / 85070591730234615865843651857942052864 : ℚ), (67739726296020128620864394885122709 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-65933247641745168049918900785523351 / 340282366920938463463374607431768211456 : ℚ), (-65933247597348162984925887486097611 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(53521899412526610423796962795720347 / 340282366920938463463374607431768211456 : ℚ), (53521899446884413027824283605452969 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8728922939235603685278603873122547 / 85070591730234615865843651857942052864 : ℚ), (-17457845866523743943794867111352817 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16708360845745435779817935018945993 / 340282366920938463463374607431768211456 : ℚ), (16708360860535205929071393585779899 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3943106819031684707577543603626509 / 340282366920938463463374607431768211456 : ℚ), (-3943106810967101167734220968081785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2086896309248491872802804361199127 / 340282366920938463463374607431768211456 : ℚ), (-2086896305417616642460622516728283 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3229839442242794426351179821836997 / 340282366920938463463374607431768211456 : ℚ), (3229839443807503090824212167802263 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2255161498246905217109799273236163 / 340282366920938463463374607431768211456 : ℚ), (-2255161497706112487624749007879791 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(539806187242609377458936340669353 / 170141183460469231731687303715884105728 : ℚ), (539806187320074252830142028882203 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-377975224335591874259535915207015 / 340282366920938463463374607431768211456 : ℚ), (-188987612149907814526878184454505 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(48147077487474182190681645882663 / 170141183460469231731687303715884105728 : ℚ), (96294154981343139440066271872007 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8517807670874041487738331593191 / 170141183460469231731687303715884105728 : ℚ), (-17035615340918265480626733590949 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(117453893765142424442009862003 / 21267647932558653966460912964485513216 : ℚ), (939631150155900814054589249823 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (81412307212445281637884130787 / 170141183460469231731687303715884105728 : ℚ)⟩



































































































private def root120_checked_addContour : Model := ⟨[⟨root120_checked_addContour_q000, root120_checked_addContour_q001⟩, ⟨root120_checked_addContour_q002, root120_checked_addContour_q003⟩, ⟨root120_checked_addContour_q004, root120_checked_addContour_q005⟩, ⟨root120_checked_addContour_q006, root120_checked_addContour_q007⟩, ⟨root120_checked_addContour_q008, root120_checked_addContour_q009⟩, ⟨root120_checked_addContour_q010, root120_checked_addContour_q011⟩, ⟨root120_checked_addContour_q012, root120_checked_addContour_q013⟩, ⟨root120_checked_addContour_q014, root120_checked_addContour_q015⟩, ⟨root120_checked_addContour_q016, root120_checked_addContour_q017⟩, ⟨root120_checked_addContour_q018, root120_checked_addContour_q019⟩, ⟨root120_checked_addContour_q020, root120_checked_addContour_q021⟩, ⟨root120_checked_addContour_q022, root120_checked_addContour_q023⟩, ⟨root120_checked_addContour_q024, root120_checked_addContour_q025⟩, ⟨root120_checked_addContour_q026, root120_checked_addContour_q027⟩, ⟨root120_checked_addContour_q028, root120_checked_addContour_q029⟩, ⟨root120_checked_addContour_q030, root120_checked_addContour_q031⟩, ⟨root120_checked_addContour_q032, root120_checked_addContour_q033⟩, ⟨root120_checked_addContour_q034, root120_checked_addContour_q035⟩, ⟨root120_checked_addContour_q036, root120_checked_addContour_q037⟩, ⟨root120_checked_addContour_q038, root120_checked_addContour_q039⟩, ⟨root120_checked_addContour_q040, root120_checked_addContour_q041⟩, ⟨root120_checked_addContour_q042, root120_checked_addContour_q043⟩, ⟨root120_checked_addContour_q044, root120_checked_addContour_q045⟩, ⟨root120_checked_addContour_q046, root120_checked_addContour_q047⟩, ⟨root120_checked_addContour_q048, root120_checked_addContour_q049⟩, ⟨root120_checked_addContour_q050, root120_checked_addContour_q051⟩, ⟨root120_checked_addContour_q052, root120_checked_addContour_q053⟩, ⟨root120_checked_addContour_q054, root120_checked_addContour_q055⟩, ⟨root120_checked_addContour_q056, root120_checked_addContour_q057⟩, ⟨root120_checked_addContour_q058, root120_checked_addContour_q059⟩, ⟨root120_checked_addContour_q060, root120_checked_addContour_q061⟩, ⟨root120_checked_addContour_q062, root120_checked_addContour_q063⟩, ⟨root120_checked_addContour_q064, root120_checked_addContour_q065⟩, ⟨root120_checked_addContour_q066, root120_checked_addContour_q067⟩, ⟨root120_checked_addContour_q068, root120_checked_addContour_q069⟩, ⟨root120_checked_addContour_q070, root120_checked_addContour_q071⟩, ⟨root120_checked_addContour_q072, root120_checked_addContour_q073⟩, ⟨root120_checked_addContour_q074, root120_checked_addContour_q075⟩, ⟨root120_checked_addContour_q076, root120_checked_addContour_q077⟩, ⟨root120_checked_addContour_q078, root120_checked_addContour_q079⟩, ⟨root120_checked_addContour_q080, root120_checked_addContour_q081⟩, ⟨root120_checked_addContour_q082, root120_checked_addContour_q083⟩, ⟨root120_checked_addContour_q084, root120_checked_addContour_q085⟩, ⟨root120_checked_addContour_q086, root120_checked_addContour_q087⟩, ⟨root120_checked_addContour_q088, root120_checked_addContour_q089⟩, ⟨root120_checked_addContour_q090, root120_checked_addContour_q091⟩, ⟨root120_checked_addContour_q092, root120_checked_addContour_q093⟩, ⟨root120_checked_addContour_q094, root120_checked_addContour_q095⟩, ⟨root120_checked_addContour_q096, root120_checked_addContour_q097⟩], root120_checked_addContour_q098⟩
private theorem root120_checked_addContour_eq : root120_checked_addContour = addContour := by
  simp only [root120_checked_addContour, addContour, root120_checked_addContour_q000_eq, root120_checked_addContour_q001_eq, root120_checked_addContour_q002_eq, root120_checked_addContour_q003_eq, root120_checked_addContour_q004_eq, root120_checked_addContour_q005_eq, root120_checked_addContour_q006_eq, root120_checked_addContour_q007_eq, root120_checked_addContour_q008_eq, root120_checked_addContour_q009_eq, root120_checked_addContour_q010_eq, root120_checked_addContour_q011_eq, root120_checked_addContour_q012_eq, root120_checked_addContour_q013_eq, root120_checked_addContour_q014_eq, root120_checked_addContour_q015_eq, root120_checked_addContour_q016_eq, root120_checked_addContour_q017_eq, root120_checked_addContour_q018_eq, root120_checked_addContour_q019_eq, root120_checked_addContour_q020_eq, root120_checked_addContour_q021_eq, root120_checked_addContour_q022_eq, root120_checked_addContour_q023_eq, root120_checked_addContour_q024_eq, root120_checked_addContour_q025_eq, root120_checked_addContour_q026_eq, root120_checked_addContour_q027_eq, root120_checked_addContour_q028_eq, root120_checked_addContour_q029_eq, root120_checked_addContour_q030_eq, root120_checked_addContour_q031_eq, root120_checked_addContour_q032_eq, root120_checked_addContour_q033_eq, root120_checked_addContour_q034_eq, root120_checked_addContour_q035_eq, root120_checked_addContour_q036_eq, root120_checked_addContour_q037_eq, root120_checked_addContour_q038_eq, root120_checked_addContour_q039_eq, root120_checked_addContour_q040_eq, root120_checked_addContour_q041_eq, root120_checked_addContour_q042_eq, root120_checked_addContour_q043_eq, root120_checked_addContour_q044_eq, root120_checked_addContour_q045_eq, root120_checked_addContour_q046_eq, root120_checked_addContour_q047_eq, root120_checked_addContour_q048_eq, root120_checked_addContour_q049_eq, root120_checked_addContour_q050_eq, root120_checked_addContour_q051_eq, root120_checked_addContour_q052_eq, root120_checked_addContour_q053_eq, root120_checked_addContour_q054_eq, root120_checked_addContour_q055_eq, root120_checked_addContour_q056_eq, root120_checked_addContour_q057_eq, root120_checked_addContour_q058_eq, root120_checked_addContour_q059_eq, root120_checked_addContour_q060_eq, root120_checked_addContour_q061_eq, root120_checked_addContour_q062_eq, root120_checked_addContour_q063_eq, root120_checked_addContour_q064_eq, root120_checked_addContour_q065_eq, root120_checked_addContour_q066_eq, root120_checked_addContour_q067_eq, root120_checked_addContour_q068_eq, root120_checked_addContour_q069_eq, root120_checked_addContour_q070_eq, root120_checked_addContour_q071_eq, root120_checked_addContour_q072_eq, root120_checked_addContour_q073_eq, root120_checked_addContour_q074_eq, root120_checked_addContour_q075_eq, root120_checked_addContour_q076_eq, root120_checked_addContour_q077_eq, root120_checked_addContour_q078_eq, root120_checked_addContour_q079_eq, root120_checked_addContour_q080_eq, root120_checked_addContour_q081_eq, root120_checked_addContour_q082_eq, root120_checked_addContour_q083_eq, root120_checked_addContour_q084_eq, root120_checked_addContour_q085_eq, root120_checked_addContour_q086_eq, root120_checked_addContour_q087_eq, root120_checked_addContour_q088_eq, root120_checked_addContour_q089_eq, root120_checked_addContour_q090_eq, root120_checked_addContour_q091_eq, root120_checked_addContour_q092_eq, root120_checked_addContour_q093_eq, root120_checked_addContour_q094_eq, root120_checked_addContour_q095_eq, root120_checked_addContour_q096_eq, root120_checked_addContour_q097_eq, root120_checked_addContour_q098_eq]

theorem addContour_eq : s390.model.add c049.1 = addContour := by
  rw [← root120_checked_addContour_eq]
  decide +kernel

def addLinear : Model := ⟨[⟨(-11775577733863324084686048260143020384694780952903254602038915981 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ), (-11775577733706905107411505072547510759247428778979882381496628907 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ)⟩, ⟨(-2440307824858442956381546460288165866467821097266090631382726699 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ), (-610076956188365361628663840173461751639706007937088160839623857 / 1237940039285380274899124224000000000000000000000000000000000000 : ℚ)⟩, ⟨(30766293262674852597881057153442966145 / 340282366920938463463374607431768211456 : ℚ), (30766293262675941177148577472041586621 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2889103356134252740425793997855628743587 / 170141183460469231731687303715884105728 : ℚ), (2889103356134253199201809700181451492259 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-2498134206180059514747733941358601117565 / 170141183460469231731687303715884105728 : ℚ), (-624533551545014769924622985375842769523 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(239153457441761974225754755849467314362167 / 170141183460469231731687303715884105728 : ℚ), (478306914883523949331673012464315206824131 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-265328189448747781959134952639512012223945 / 170141183460469231731687303715884105728 : ℚ), (-265328189448747781495411020148927001153235 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(90383786428589155476773019673316148932229763 / 340282366920938463463374607431768211456 : ℚ), (90383786428589155477778221272092182200633211 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-28449696554939600538692592567566685437563005 / 85070591730234615865843651857942052864 : ℚ), (-113798786219758402153658190877158885020916373 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(23079382869049064066815585504791816113400296663 / 340282366920938463463374607431768211456 : ℚ), (23079382869049064066816835589882105335613074861 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7766192022766866924298498696274304143468227881 / 85070591730234615865843651857942052864 : ℚ), (-31064768091067467697192572129084700188542682161 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3394580797812397644614369443508508921875634777489 / 170141183460469231731687303715884105728 : ℚ), (1697290398906198822307185130605675451905216150069 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-4762251024452042790458275355123931391792735460933 / 170141183460469231731687303715884105728 : ℚ), (-9524502048904085580916548814609054545474762694759 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1084673541358836483799849774690812095425592771402415 / 170141183460469231731687303715884105728 : ℚ), (2169347082717672967599699551594272604731300591848361 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3130891465764087162728130707745035667173209110977869 / 340282366920938463463374607431768211456 : ℚ), (-782722866441021790682032676286747384766563561820657 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(732307780099041676873180309639301013354454066755894753 / 340282366920938463463374607431768211456 : ℚ), (366153890049520838436590154821183615304424796173126947 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-67436322860822887688468568867891382144200344545754295 / 21267647932558653966460912964485513216 : ℚ), (-539490582886583101507748550941313602196971494376602967 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(64293547473257274902675564078929290183338071240208352607 / 85070591730234615865843651857942052864 : ℚ), (257174189893029099610702256315721486710347517555503435799 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-192471418376039404235119412562967994296056977234813610793 / 170141183460469231731687303715884105728 : ℚ), (-384942836752078808470238825125930822285898245930261278295 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(442076535113547372227709567233157626593043744463265487468069 / 85070591730234615865843651857942052864 : ℚ), (221038267556773686113854783616578814070143493491530276545567 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-14344682136095831016954436334835 / 340282366920938463463374607431768211456 : ℚ), (-7172337350712686323952734784457 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3050089575014973894111875791265 / 340282366920938463463374607431768211456 : ℚ), (-3050080621533375548422927343215 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(959128271012431421854861735369 / 170141183460469231731687303715884105728 : ℚ), (1918267349062910555467870039541 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-817798251533730092991382658863 / 340282366920938463463374607431768211456 : ℚ), (-408892590257027728195354227159 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2637163814491319945528527936207 / 42535295865117307932921825928971026432 : ℚ), (21097326353349129780693310279367 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-23020818937826445152397289888615 / 85070591730234615865843651857942052864 : ℚ), (-92083256536950998236624950220371 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(361760574215256732338257291510531 / 340282366920938463463374607431768211456 : ℚ), (361760597532666381215484720418401 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-590044889659413596166763851814045 / 170141183460469231731687303715884105728 : ℚ), (-18438902360602430055201516660053 / 5316911983139663491615228241121378304 : ℚ)⟩, ⟨(409629544483133547215767625597201 / 42535295865117307932921825928971026432 : ℚ), (3277036389852948701893035285524081 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-244287947594862157896515301083897 / 10633823966279326983230456482242756608 : ℚ), (-61071986583379904476235610026941 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(2012810013616743933051355697637277 / 42535295865117307932921825928971026432 : ℚ), (8051240077881958567856719358024941 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3589747951223598267780810046104117 / 42535295865117307932921825928971026432 : ℚ), (-28717983557352414945631063873927395 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(44346413398098062624611079897653705 / 340282366920938463463374607431768211456 : ℚ), (11086603363502231593935914508291403 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-59144716312325697398655398223065751 / 340282366920938463463374607431768211456 : ℚ), (-29572358128155354585301312700406535 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16934931560987483086064870365485835 / 85070591730234615865843651857942052864 : ℚ), (67739726296020128620864394885122709 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-65933247641745168049918900785523351 / 340282366920938463463374607431768211456 : ℚ), (-65933247597348162984925887486097611 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(53521899412526610423796962795720347 / 340282366920938463463374607431768211456 : ℚ), (53521899446884413027824283605452969 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8728922939235603685278603873122547 / 85070591730234615865843651857942052864 : ℚ), (-17457845866523743943794867111352817 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16708360845745435779817935018945993 / 340282366920938463463374607431768211456 : ℚ), (16708360860535205929071393585779899 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3943106819031684707577543603626509 / 340282366920938463463374607431768211456 : ℚ), (-3943106810967101167734220968081785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2086896309248491872802804361199127 / 340282366920938463463374607431768211456 : ℚ), (-2086896305417616642460622516728283 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3229839442242794426351179821836997 / 340282366920938463463374607431768211456 : ℚ), (3229839443807503090824212167802263 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2255161498246905217109799273236163 / 340282366920938463463374607431768211456 : ℚ), (-2255161497706112487624749007879791 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(539806187242609377458936340669353 / 170141183460469231731687303715884105728 : ℚ), (539806187320074252830142028882203 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-377975224335591874259535915207015 / 340282366920938463463374607431768211456 : ℚ), (-188987612149907814526878184454505 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(48147077487474182190681645882663 / 170141183460469231731687303715884105728 : ℚ), (96294154981343139440066271872007 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8517807670874041487738331593191 / 170141183460469231731687303715884105728 : ℚ), (-17035615340918265480626733590949 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(117453893765142424442009862003 / 21267647932558653966460912964485513216 : ℚ), (939631150155900814054589249823 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (81412307212445281637884130787 / 170141183460469231731687303715884105728 : ℚ)⟩



































































































private def root120_checked_addLinear : Model := ⟨[⟨root120_checked_addLinear_q000, root120_checked_addLinear_q001⟩, ⟨root120_checked_addLinear_q002, root120_checked_addLinear_q003⟩, ⟨root120_checked_addLinear_q004, root120_checked_addLinear_q005⟩, ⟨root120_checked_addLinear_q006, root120_checked_addLinear_q007⟩, ⟨root120_checked_addLinear_q008, root120_checked_addLinear_q009⟩, ⟨root120_checked_addLinear_q010, root120_checked_addLinear_q011⟩, ⟨root120_checked_addLinear_q012, root120_checked_addLinear_q013⟩, ⟨root120_checked_addLinear_q014, root120_checked_addLinear_q015⟩, ⟨root120_checked_addLinear_q016, root120_checked_addLinear_q017⟩, ⟨root120_checked_addLinear_q018, root120_checked_addLinear_q019⟩, ⟨root120_checked_addLinear_q020, root120_checked_addLinear_q021⟩, ⟨root120_checked_addLinear_q022, root120_checked_addLinear_q023⟩, ⟨root120_checked_addLinear_q024, root120_checked_addLinear_q025⟩, ⟨root120_checked_addLinear_q026, root120_checked_addLinear_q027⟩, ⟨root120_checked_addLinear_q028, root120_checked_addLinear_q029⟩, ⟨root120_checked_addLinear_q030, root120_checked_addLinear_q031⟩, ⟨root120_checked_addLinear_q032, root120_checked_addLinear_q033⟩, ⟨root120_checked_addLinear_q034, root120_checked_addLinear_q035⟩, ⟨root120_checked_addLinear_q036, root120_checked_addLinear_q037⟩, ⟨root120_checked_addLinear_q038, root120_checked_addLinear_q039⟩, ⟨root120_checked_addLinear_q040, root120_checked_addLinear_q041⟩, ⟨root120_checked_addLinear_q042, root120_checked_addLinear_q043⟩, ⟨root120_checked_addLinear_q044, root120_checked_addLinear_q045⟩, ⟨root120_checked_addLinear_q046, root120_checked_addLinear_q047⟩, ⟨root120_checked_addLinear_q048, root120_checked_addLinear_q049⟩, ⟨root120_checked_addLinear_q050, root120_checked_addLinear_q051⟩, ⟨root120_checked_addLinear_q052, root120_checked_addLinear_q053⟩, ⟨root120_checked_addLinear_q054, root120_checked_addLinear_q055⟩, ⟨root120_checked_addLinear_q056, root120_checked_addLinear_q057⟩, ⟨root120_checked_addLinear_q058, root120_checked_addLinear_q059⟩, ⟨root120_checked_addLinear_q060, root120_checked_addLinear_q061⟩, ⟨root120_checked_addLinear_q062, root120_checked_addLinear_q063⟩, ⟨root120_checked_addLinear_q064, root120_checked_addLinear_q065⟩, ⟨root120_checked_addLinear_q066, root120_checked_addLinear_q067⟩, ⟨root120_checked_addLinear_q068, root120_checked_addLinear_q069⟩, ⟨root120_checked_addLinear_q070, root120_checked_addLinear_q071⟩, ⟨root120_checked_addLinear_q072, root120_checked_addLinear_q073⟩, ⟨root120_checked_addLinear_q074, root120_checked_addLinear_q075⟩, ⟨root120_checked_addLinear_q076, root120_checked_addLinear_q077⟩, ⟨root120_checked_addLinear_q078, root120_checked_addLinear_q079⟩, ⟨root120_checked_addLinear_q080, root120_checked_addLinear_q081⟩, ⟨root120_checked_addLinear_q082, root120_checked_addLinear_q083⟩, ⟨root120_checked_addLinear_q084, root120_checked_addLinear_q085⟩, ⟨root120_checked_addLinear_q086, root120_checked_addLinear_q087⟩, ⟨root120_checked_addLinear_q088, root120_checked_addLinear_q089⟩, ⟨root120_checked_addLinear_q090, root120_checked_addLinear_q091⟩, ⟨root120_checked_addLinear_q092, root120_checked_addLinear_q093⟩, ⟨root120_checked_addLinear_q094, root120_checked_addLinear_q095⟩, ⟨root120_checked_addLinear_q096, root120_checked_addLinear_q097⟩], root120_checked_addLinear_q098⟩
private theorem root120_checked_addLinear_eq : root120_checked_addLinear = addLinear := by
  simp only [root120_checked_addLinear, addLinear, root120_checked_addLinear_q000_eq, root120_checked_addLinear_q001_eq, root120_checked_addLinear_q002_eq, root120_checked_addLinear_q003_eq, root120_checked_addLinear_q004_eq, root120_checked_addLinear_q005_eq, root120_checked_addLinear_q006_eq, root120_checked_addLinear_q007_eq, root120_checked_addLinear_q008_eq, root120_checked_addLinear_q009_eq, root120_checked_addLinear_q010_eq, root120_checked_addLinear_q011_eq, root120_checked_addLinear_q012_eq, root120_checked_addLinear_q013_eq, root120_checked_addLinear_q014_eq, root120_checked_addLinear_q015_eq, root120_checked_addLinear_q016_eq, root120_checked_addLinear_q017_eq, root120_checked_addLinear_q018_eq, root120_checked_addLinear_q019_eq, root120_checked_addLinear_q020_eq, root120_checked_addLinear_q021_eq, root120_checked_addLinear_q022_eq, root120_checked_addLinear_q023_eq, root120_checked_addLinear_q024_eq, root120_checked_addLinear_q025_eq, root120_checked_addLinear_q026_eq, root120_checked_addLinear_q027_eq, root120_checked_addLinear_q028_eq, root120_checked_addLinear_q029_eq, root120_checked_addLinear_q030_eq, root120_checked_addLinear_q031_eq, root120_checked_addLinear_q032_eq, root120_checked_addLinear_q033_eq, root120_checked_addLinear_q034_eq, root120_checked_addLinear_q035_eq, root120_checked_addLinear_q036_eq, root120_checked_addLinear_q037_eq, root120_checked_addLinear_q038_eq, root120_checked_addLinear_q039_eq, root120_checked_addLinear_q040_eq, root120_checked_addLinear_q041_eq, root120_checked_addLinear_q042_eq, root120_checked_addLinear_q043_eq, root120_checked_addLinear_q044_eq, root120_checked_addLinear_q045_eq, root120_checked_addLinear_q046_eq, root120_checked_addLinear_q047_eq, root120_checked_addLinear_q048_eq, root120_checked_addLinear_q049_eq, root120_checked_addLinear_q050_eq, root120_checked_addLinear_q051_eq, root120_checked_addLinear_q052_eq, root120_checked_addLinear_q053_eq, root120_checked_addLinear_q054_eq, root120_checked_addLinear_q055_eq, root120_checked_addLinear_q056_eq, root120_checked_addLinear_q057_eq, root120_checked_addLinear_q058_eq, root120_checked_addLinear_q059_eq, root120_checked_addLinear_q060_eq, root120_checked_addLinear_q061_eq, root120_checked_addLinear_q062_eq, root120_checked_addLinear_q063_eq, root120_checked_addLinear_q064_eq, root120_checked_addLinear_q065_eq, root120_checked_addLinear_q066_eq, root120_checked_addLinear_q067_eq, root120_checked_addLinear_q068_eq, root120_checked_addLinear_q069_eq, root120_checked_addLinear_q070_eq, root120_checked_addLinear_q071_eq, root120_checked_addLinear_q072_eq, root120_checked_addLinear_q073_eq, root120_checked_addLinear_q074_eq, root120_checked_addLinear_q075_eq, root120_checked_addLinear_q076_eq, root120_checked_addLinear_q077_eq, root120_checked_addLinear_q078_eq, root120_checked_addLinear_q079_eq, root120_checked_addLinear_q080_eq, root120_checked_addLinear_q081_eq, root120_checked_addLinear_q082_eq, root120_checked_addLinear_q083_eq, root120_checked_addLinear_q084_eq, root120_checked_addLinear_q085_eq, root120_checked_addLinear_q086_eq, root120_checked_addLinear_q087_eq, root120_checked_addLinear_q088_eq, root120_checked_addLinear_q089_eq, root120_checked_addLinear_q090_eq, root120_checked_addLinear_q091_eq, root120_checked_addLinear_q092_eq, root120_checked_addLinear_q093_eq, root120_checked_addLinear_q094_eq, root120_checked_addLinear_q095_eq, root120_checked_addLinear_q096_eq, root120_checked_addLinear_q097_eq, root120_checked_addLinear_q098_eq]

theorem addLinear_eq : addContour.add linear = addLinear := by
  rw [← root120_checked_addLinear_eq]
  decide +kernel

def addConstant : Model := ⟨[⟨(-8436193723719661983316554438775718178101974355254655111253147157841 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ), (-8436193723639575466951988144080072004525201175183573630214281251827 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ)⟩, ⟨(-2440307824858442956381546460288165866467821097266090631382726699 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ), (-610076956188365361628663840173461751639706007937088160839623857 / 1237940039285380274899124224000000000000000000000000000000000000 : ℚ)⟩, ⟨(30766293262674852597881057153442966145 / 340282366920938463463374607431768211456 : ℚ), (30766293262675941177148577472041586621 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2889103356134252740425793997855628743587 / 170141183460469231731687303715884105728 : ℚ), (2889103356134253199201809700181451492259 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-2498134206180059514747733941358601117565 / 170141183460469231731687303715884105728 : ℚ), (-624533551545014769924622985375842769523 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(239153457441761974225754755849467314362167 / 170141183460469231731687303715884105728 : ℚ), (478306914883523949331673012464315206824131 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-265328189448747781959134952639512012223945 / 170141183460469231731687303715884105728 : ℚ), (-265328189448747781495411020148927001153235 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(90383786428589155476773019673316148932229763 / 340282366920938463463374607431768211456 : ℚ), (90383786428589155477778221272092182200633211 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-28449696554939600538692592567566685437563005 / 85070591730234615865843651857942052864 : ℚ), (-113798786219758402153658190877158885020916373 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(23079382869049064066815585504791816113400296663 / 340282366920938463463374607431768211456 : ℚ), (23079382869049064066816835589882105335613074861 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7766192022766866924298498696274304143468227881 / 85070591730234615865843651857942052864 : ℚ), (-31064768091067467697192572129084700188542682161 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3394580797812397644614369443508508921875634777489 / 170141183460469231731687303715884105728 : ℚ), (1697290398906198822307185130605675451905216150069 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-4762251024452042790458275355123931391792735460933 / 170141183460469231731687303715884105728 : ℚ), (-9524502048904085580916548814609054545474762694759 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1084673541358836483799849774690812095425592771402415 / 170141183460469231731687303715884105728 : ℚ), (2169347082717672967599699551594272604731300591848361 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3130891465764087162728130707745035667173209110977869 / 340282366920938463463374607431768211456 : ℚ), (-782722866441021790682032676286747384766563561820657 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(732307780099041676873180309639301013354454066755894753 / 340282366920938463463374607431768211456 : ℚ), (366153890049520838436590154821183615304424796173126947 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-67436322860822887688468568867891382144200344545754295 / 21267647932558653966460912964485513216 : ℚ), (-539490582886583101507748550941313602196971494376602967 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(64293547473257274902675564078929290183338071240208352607 / 85070591730234615865843651857942052864 : ℚ), (257174189893029099610702256315721486710347517555503435799 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-192471418376039404235119412562967994296056977234813610793 / 170141183460469231731687303715884105728 : ℚ), (-384942836752078808470238825125930822285898245930261278295 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(442076535113547372227709567233157626593043744463265487468069 / 85070591730234615865843651857942052864 : ℚ), (221038267556773686113854783616578814070143493491530276545567 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-14344682136095831016954436334835 / 340282366920938463463374607431768211456 : ℚ), (-7172337350712686323952734784457 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3050089575014973894111875791265 / 340282366920938463463374607431768211456 : ℚ), (-3050080621533375548422927343215 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(959128271012431421854861735369 / 170141183460469231731687303715884105728 : ℚ), (1918267349062910555467870039541 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-817798251533730092991382658863 / 340282366920938463463374607431768211456 : ℚ), (-408892590257027728195354227159 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2637163814491319945528527936207 / 42535295865117307932921825928971026432 : ℚ), (21097326353349129780693310279367 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-23020818937826445152397289888615 / 85070591730234615865843651857942052864 : ℚ), (-92083256536950998236624950220371 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(361760574215256732338257291510531 / 340282366920938463463374607431768211456 : ℚ), (361760597532666381215484720418401 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-590044889659413596166763851814045 / 170141183460469231731687303715884105728 : ℚ), (-18438902360602430055201516660053 / 5316911983139663491615228241121378304 : ℚ)⟩, ⟨(409629544483133547215767625597201 / 42535295865117307932921825928971026432 : ℚ), (3277036389852948701893035285524081 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-244287947594862157896515301083897 / 10633823966279326983230456482242756608 : ℚ), (-61071986583379904476235610026941 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(2012810013616743933051355697637277 / 42535295865117307932921825928971026432 : ℚ), (8051240077881958567856719358024941 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3589747951223598267780810046104117 / 42535295865117307932921825928971026432 : ℚ), (-28717983557352414945631063873927395 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(44346413398098062624611079897653705 / 340282366920938463463374607431768211456 : ℚ), (11086603363502231593935914508291403 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-59144716312325697398655398223065751 / 340282366920938463463374607431768211456 : ℚ), (-29572358128155354585301312700406535 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16934931560987483086064870365485835 / 85070591730234615865843651857942052864 : ℚ), (67739726296020128620864394885122709 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-65933247641745168049918900785523351 / 340282366920938463463374607431768211456 : ℚ), (-65933247597348162984925887486097611 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(53521899412526610423796962795720347 / 340282366920938463463374607431768211456 : ℚ), (53521899446884413027824283605452969 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8728922939235603685278603873122547 / 85070591730234615865843651857942052864 : ℚ), (-17457845866523743943794867111352817 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16708360845745435779817935018945993 / 340282366920938463463374607431768211456 : ℚ), (16708360860535205929071393585779899 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3943106819031684707577543603626509 / 340282366920938463463374607431768211456 : ℚ), (-3943106810967101167734220968081785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2086896309248491872802804361199127 / 340282366920938463463374607431768211456 : ℚ), (-2086896305417616642460622516728283 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3229839442242794426351179821836997 / 340282366920938463463374607431768211456 : ℚ), (3229839443807503090824212167802263 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2255161498246905217109799273236163 / 340282366920938463463374607431768211456 : ℚ), (-2255161497706112487624749007879791 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(539806187242609377458936340669353 / 170141183460469231731687303715884105728 : ℚ), (539806187320074252830142028882203 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-377975224335591874259535915207015 / 340282366920938463463374607431768211456 : ℚ), (-188987612149907814526878184454505 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(48147077487474182190681645882663 / 170141183460469231731687303715884105728 : ℚ), (96294154981343139440066271872007 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8517807670874041487738331593191 / 170141183460469231731687303715884105728 : ℚ), (-17035615340918265480626733590949 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(117453893765142424442009862003 / 21267647932558653966460912964485513216 : ℚ), (939631150155900814054589249823 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (81412307212445281637884130787 / 170141183460469231731687303715884105728 : ℚ)⟩



































































































private def root120_checked_addConstant : Model := ⟨[⟨root120_checked_addConstant_q000, root120_checked_addConstant_q001⟩, ⟨root120_checked_addConstant_q002, root120_checked_addConstant_q003⟩, ⟨root120_checked_addConstant_q004, root120_checked_addConstant_q005⟩, ⟨root120_checked_addConstant_q006, root120_checked_addConstant_q007⟩, ⟨root120_checked_addConstant_q008, root120_checked_addConstant_q009⟩, ⟨root120_checked_addConstant_q010, root120_checked_addConstant_q011⟩, ⟨root120_checked_addConstant_q012, root120_checked_addConstant_q013⟩, ⟨root120_checked_addConstant_q014, root120_checked_addConstant_q015⟩, ⟨root120_checked_addConstant_q016, root120_checked_addConstant_q017⟩, ⟨root120_checked_addConstant_q018, root120_checked_addConstant_q019⟩, ⟨root120_checked_addConstant_q020, root120_checked_addConstant_q021⟩, ⟨root120_checked_addConstant_q022, root120_checked_addConstant_q023⟩, ⟨root120_checked_addConstant_q024, root120_checked_addConstant_q025⟩, ⟨root120_checked_addConstant_q026, root120_checked_addConstant_q027⟩, ⟨root120_checked_addConstant_q028, root120_checked_addConstant_q029⟩, ⟨root120_checked_addConstant_q030, root120_checked_addConstant_q031⟩, ⟨root120_checked_addConstant_q032, root120_checked_addConstant_q033⟩, ⟨root120_checked_addConstant_q034, root120_checked_addConstant_q035⟩, ⟨root120_checked_addConstant_q036, root120_checked_addConstant_q037⟩, ⟨root120_checked_addConstant_q038, root120_checked_addConstant_q039⟩, ⟨root120_checked_addConstant_q040, root120_checked_addConstant_q041⟩, ⟨root120_checked_addConstant_q042, root120_checked_addConstant_q043⟩, ⟨root120_checked_addConstant_q044, root120_checked_addConstant_q045⟩, ⟨root120_checked_addConstant_q046, root120_checked_addConstant_q047⟩, ⟨root120_checked_addConstant_q048, root120_checked_addConstant_q049⟩, ⟨root120_checked_addConstant_q050, root120_checked_addConstant_q051⟩, ⟨root120_checked_addConstant_q052, root120_checked_addConstant_q053⟩, ⟨root120_checked_addConstant_q054, root120_checked_addConstant_q055⟩, ⟨root120_checked_addConstant_q056, root120_checked_addConstant_q057⟩, ⟨root120_checked_addConstant_q058, root120_checked_addConstant_q059⟩, ⟨root120_checked_addConstant_q060, root120_checked_addConstant_q061⟩, ⟨root120_checked_addConstant_q062, root120_checked_addConstant_q063⟩, ⟨root120_checked_addConstant_q064, root120_checked_addConstant_q065⟩, ⟨root120_checked_addConstant_q066, root120_checked_addConstant_q067⟩, ⟨root120_checked_addConstant_q068, root120_checked_addConstant_q069⟩, ⟨root120_checked_addConstant_q070, root120_checked_addConstant_q071⟩, ⟨root120_checked_addConstant_q072, root120_checked_addConstant_q073⟩, ⟨root120_checked_addConstant_q074, root120_checked_addConstant_q075⟩, ⟨root120_checked_addConstant_q076, root120_checked_addConstant_q077⟩, ⟨root120_checked_addConstant_q078, root120_checked_addConstant_q079⟩, ⟨root120_checked_addConstant_q080, root120_checked_addConstant_q081⟩, ⟨root120_checked_addConstant_q082, root120_checked_addConstant_q083⟩, ⟨root120_checked_addConstant_q084, root120_checked_addConstant_q085⟩, ⟨root120_checked_addConstant_q086, root120_checked_addConstant_q087⟩, ⟨root120_checked_addConstant_q088, root120_checked_addConstant_q089⟩, ⟨root120_checked_addConstant_q090, root120_checked_addConstant_q091⟩, ⟨root120_checked_addConstant_q092, root120_checked_addConstant_q093⟩, ⟨root120_checked_addConstant_q094, root120_checked_addConstant_q095⟩, ⟨root120_checked_addConstant_q096, root120_checked_addConstant_q097⟩], root120_checked_addConstant_q098⟩
private theorem root120_checked_addConstant_eq : root120_checked_addConstant = addConstant := by
  simp only [root120_checked_addConstant, addConstant, root120_checked_addConstant_q000_eq, root120_checked_addConstant_q001_eq, root120_checked_addConstant_q002_eq, root120_checked_addConstant_q003_eq, root120_checked_addConstant_q004_eq, root120_checked_addConstant_q005_eq, root120_checked_addConstant_q006_eq, root120_checked_addConstant_q007_eq, root120_checked_addConstant_q008_eq, root120_checked_addConstant_q009_eq, root120_checked_addConstant_q010_eq, root120_checked_addConstant_q011_eq, root120_checked_addConstant_q012_eq, root120_checked_addConstant_q013_eq, root120_checked_addConstant_q014_eq, root120_checked_addConstant_q015_eq, root120_checked_addConstant_q016_eq, root120_checked_addConstant_q017_eq, root120_checked_addConstant_q018_eq, root120_checked_addConstant_q019_eq, root120_checked_addConstant_q020_eq, root120_checked_addConstant_q021_eq, root120_checked_addConstant_q022_eq, root120_checked_addConstant_q023_eq, root120_checked_addConstant_q024_eq, root120_checked_addConstant_q025_eq, root120_checked_addConstant_q026_eq, root120_checked_addConstant_q027_eq, root120_checked_addConstant_q028_eq, root120_checked_addConstant_q029_eq, root120_checked_addConstant_q030_eq, root120_checked_addConstant_q031_eq, root120_checked_addConstant_q032_eq, root120_checked_addConstant_q033_eq, root120_checked_addConstant_q034_eq, root120_checked_addConstant_q035_eq, root120_checked_addConstant_q036_eq, root120_checked_addConstant_q037_eq, root120_checked_addConstant_q038_eq, root120_checked_addConstant_q039_eq, root120_checked_addConstant_q040_eq, root120_checked_addConstant_q041_eq, root120_checked_addConstant_q042_eq, root120_checked_addConstant_q043_eq, root120_checked_addConstant_q044_eq, root120_checked_addConstant_q045_eq, root120_checked_addConstant_q046_eq, root120_checked_addConstant_q047_eq, root120_checked_addConstant_q048_eq, root120_checked_addConstant_q049_eq, root120_checked_addConstant_q050_eq, root120_checked_addConstant_q051_eq, root120_checked_addConstant_q052_eq, root120_checked_addConstant_q053_eq, root120_checked_addConstant_q054_eq, root120_checked_addConstant_q055_eq, root120_checked_addConstant_q056_eq, root120_checked_addConstant_q057_eq, root120_checked_addConstant_q058_eq, root120_checked_addConstant_q059_eq, root120_checked_addConstant_q060_eq, root120_checked_addConstant_q061_eq, root120_checked_addConstant_q062_eq, root120_checked_addConstant_q063_eq, root120_checked_addConstant_q064_eq, root120_checked_addConstant_q065_eq, root120_checked_addConstant_q066_eq, root120_checked_addConstant_q067_eq, root120_checked_addConstant_q068_eq, root120_checked_addConstant_q069_eq, root120_checked_addConstant_q070_eq, root120_checked_addConstant_q071_eq, root120_checked_addConstant_q072_eq, root120_checked_addConstant_q073_eq, root120_checked_addConstant_q074_eq, root120_checked_addConstant_q075_eq, root120_checked_addConstant_q076_eq, root120_checked_addConstant_q077_eq, root120_checked_addConstant_q078_eq, root120_checked_addConstant_q079_eq, root120_checked_addConstant_q080_eq, root120_checked_addConstant_q081_eq, root120_checked_addConstant_q082_eq, root120_checked_addConstant_q083_eq, root120_checked_addConstant_q084_eq, root120_checked_addConstant_q085_eq, root120_checked_addConstant_q086_eq, root120_checked_addConstant_q087_eq, root120_checked_addConstant_q088_eq, root120_checked_addConstant_q089_eq, root120_checked_addConstant_q090_eq, root120_checked_addConstant_q091_eq, root120_checked_addConstant_q092_eq, root120_checked_addConstant_q093_eq, root120_checked_addConstant_q094_eq, root120_checked_addConstant_q095_eq, root120_checked_addConstant_q096_eq, root120_checked_addConstant_q097_eq, root120_checked_addConstant_q098_eq]

theorem addConstant_eq : addLinear.add constant = addConstant := by
  rw [← root120_checked_addConstant_eq]
  decide +kernel

def rounded : Model := ⟨[⟨(-566143377282756370164360920780395997717 / 170141183460469231731687303715884105728 : ℚ), (-1132286754554763710058834933781363914523 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-167696676799038533234244744717475762117 / 340282366920938463463374607431768211456 : ℚ), (-167696676791824258809236767342258508185 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(30766293262674852597881057153442966145 / 340282366920938463463374607431768211456 : ℚ), (30766293262675941177148577472041586621 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2889103356134252740425793997855628743587 / 170141183460469231731687303715884105728 : ℚ), (2889103356134253199201809700181451492259 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-2498134206180059514747733941358601117565 / 170141183460469231731687303715884105728 : ℚ), (-624533551545014769924622985375842769523 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(239153457441761974225754755849467314362167 / 170141183460469231731687303715884105728 : ℚ), (478306914883523949331673012464315206824131 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-265328189448747781959134952639512012223945 / 170141183460469231731687303715884105728 : ℚ), (-265328189448747781495411020148927001153235 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(90383786428589155476773019673316148932229763 / 340282366920938463463374607431768211456 : ℚ), (90383786428589155477778221272092182200633211 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-28449696554939600538692592567566685437563005 / 85070591730234615865843651857942052864 : ℚ), (-113798786219758402153658190877158885020916373 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(23079382869049064066815585504791816113400296663 / 340282366920938463463374607431768211456 : ℚ), (23079382869049064066816835589882105335613074861 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7766192022766866924298498696274304143468227881 / 85070591730234615865843651857942052864 : ℚ), (-31064768091067467697192572129084700188542682161 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3394580797812397644614369443508508921875634777489 / 170141183460469231731687303715884105728 : ℚ), (1697290398906198822307185130605675451905216150069 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-4762251024452042790458275355123931391792735460933 / 170141183460469231731687303715884105728 : ℚ), (-9524502048904085580916548814609054545474762694759 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1084673541358836483799849774690812095425592771402415 / 170141183460469231731687303715884105728 : ℚ), (2169347082717672967599699551594272604731300591848361 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3130891465764087162728130707745035667173209110977869 / 340282366920938463463374607431768211456 : ℚ), (-782722866441021790682032676286747384766563561820657 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(732307780099041676873180309639301013354454066755894753 / 340282366920938463463374607431768211456 : ℚ), (366153890049520838436590154821183615304424796173126947 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-67436322860822887688468568867891382144200344545754295 / 21267647932558653966460912964485513216 : ℚ), (-539490582886583101507748550941313602196971494376602967 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(64293547473257274902675564078929290183338071240208352607 / 85070591730234615865843651857942052864 : ℚ), (257174189893029099610702256315721486710347517555503435799 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-192471418376039404235119412562967994296056977234813610793 / 170141183460469231731687303715884105728 : ℚ), (-384942836752078808470238825125930822285898245930261278295 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(442076535113547372227709567233157626593043744463265487468069 / 85070591730234615865843651857942052864 : ℚ), (221038267556773686113854783616578814070143493491530276545567 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-14344682136095831016954436334835 / 340282366920938463463374607431768211456 : ℚ), (-7172337350712686323952734784457 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3050089575014973894111875791265 / 340282366920938463463374607431768211456 : ℚ), (-3050080621533375548422927343215 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(959128271012431421854861735369 / 170141183460469231731687303715884105728 : ℚ), (1918267349062910555467870039541 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-817798251533730092991382658863 / 340282366920938463463374607431768211456 : ℚ), (-408892590257027728195354227159 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2637163814491319945528527936207 / 42535295865117307932921825928971026432 : ℚ), (21097326353349129780693310279367 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-23020818937826445152397289888615 / 85070591730234615865843651857942052864 : ℚ), (-92083256536950998236624950220371 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(361760574215256732338257291510531 / 340282366920938463463374607431768211456 : ℚ), (361760597532666381215484720418401 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-590044889659413596166763851814045 / 170141183460469231731687303715884105728 : ℚ), (-18438902360602430055201516660053 / 5316911983139663491615228241121378304 : ℚ)⟩, ⟨(409629544483133547215767625597201 / 42535295865117307932921825928971026432 : ℚ), (3277036389852948701893035285524081 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-244287947594862157896515301083897 / 10633823966279326983230456482242756608 : ℚ), (-61071986583379904476235610026941 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(2012810013616743933051355697637277 / 42535295865117307932921825928971026432 : ℚ), (8051240077881958567856719358024941 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-3589747951223598267780810046104117 / 42535295865117307932921825928971026432 : ℚ), (-28717983557352414945631063873927395 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(44346413398098062624611079897653705 / 340282366920938463463374607431768211456 : ℚ), (11086603363502231593935914508291403 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-59144716312325697398655398223065751 / 340282366920938463463374607431768211456 : ℚ), (-29572358128155354585301312700406535 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16934931560987483086064870365485835 / 85070591730234615865843651857942052864 : ℚ), (67739726296020128620864394885122709 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-65933247641745168049918900785523351 / 340282366920938463463374607431768211456 : ℚ), (-65933247597348162984925887486097611 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(53521899412526610423796962795720347 / 340282366920938463463374607431768211456 : ℚ), (53521899446884413027824283605452969 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8728922939235603685278603873122547 / 85070591730234615865843651857942052864 : ℚ), (-17457845866523743943794867111352817 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16708360845745435779817935018945993 / 340282366920938463463374607431768211456 : ℚ), (16708360860535205929071393585779899 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-3943106819031684707577543603626509 / 340282366920938463463374607431768211456 : ℚ), (-3943106810967101167734220968081785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2086896309248491872802804361199127 / 340282366920938463463374607431768211456 : ℚ), (-2086896305417616642460622516728283 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(3229839442242794426351179821836997 / 340282366920938463463374607431768211456 : ℚ), (3229839443807503090824212167802263 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2255161498246905217109799273236163 / 340282366920938463463374607431768211456 : ℚ), (-2255161497706112487624749007879791 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(539806187242609377458936340669353 / 170141183460469231731687303715884105728 : ℚ), (539806187320074252830142028882203 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-377975224335591874259535915207015 / 340282366920938463463374607431768211456 : ℚ), (-188987612149907814526878184454505 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(48147077487474182190681645882663 / 170141183460469231731687303715884105728 : ℚ), (96294154981343139440066271872007 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8517807670874041487738331593191 / 170141183460469231731687303715884105728 : ℚ), (-17035615340918265480626733590949 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(117453893765142424442009862003 / 21267647932558653966460912964485513216 : ℚ), (939631150155900814054589249823 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (81412307212445281637884130787 / 170141183460469231731687303715884105728 : ℚ)⟩



































































































private def root120_checked_rounded : Model := ⟨[⟨root120_checked_rounded_q000, root120_checked_rounded_q001⟩, ⟨root120_checked_rounded_q002, root120_checked_rounded_q003⟩, ⟨root120_checked_rounded_q004, root120_checked_rounded_q005⟩, ⟨root120_checked_rounded_q006, root120_checked_rounded_q007⟩, ⟨root120_checked_rounded_q008, root120_checked_rounded_q009⟩, ⟨root120_checked_rounded_q010, root120_checked_rounded_q011⟩, ⟨root120_checked_rounded_q012, root120_checked_rounded_q013⟩, ⟨root120_checked_rounded_q014, root120_checked_rounded_q015⟩, ⟨root120_checked_rounded_q016, root120_checked_rounded_q017⟩, ⟨root120_checked_rounded_q018, root120_checked_rounded_q019⟩, ⟨root120_checked_rounded_q020, root120_checked_rounded_q021⟩, ⟨root120_checked_rounded_q022, root120_checked_rounded_q023⟩, ⟨root120_checked_rounded_q024, root120_checked_rounded_q025⟩, ⟨root120_checked_rounded_q026, root120_checked_rounded_q027⟩, ⟨root120_checked_rounded_q028, root120_checked_rounded_q029⟩, ⟨root120_checked_rounded_q030, root120_checked_rounded_q031⟩, ⟨root120_checked_rounded_q032, root120_checked_rounded_q033⟩, ⟨root120_checked_rounded_q034, root120_checked_rounded_q035⟩, ⟨root120_checked_rounded_q036, root120_checked_rounded_q037⟩, ⟨root120_checked_rounded_q038, root120_checked_rounded_q039⟩, ⟨root120_checked_rounded_q040, root120_checked_rounded_q041⟩, ⟨root120_checked_rounded_q042, root120_checked_rounded_q043⟩, ⟨root120_checked_rounded_q044, root120_checked_rounded_q045⟩, ⟨root120_checked_rounded_q046, root120_checked_rounded_q047⟩, ⟨root120_checked_rounded_q048, root120_checked_rounded_q049⟩, ⟨root120_checked_rounded_q050, root120_checked_rounded_q051⟩, ⟨root120_checked_rounded_q052, root120_checked_rounded_q053⟩, ⟨root120_checked_rounded_q054, root120_checked_rounded_q055⟩, ⟨root120_checked_rounded_q056, root120_checked_rounded_q057⟩, ⟨root120_checked_rounded_q058, root120_checked_rounded_q059⟩, ⟨root120_checked_rounded_q060, root120_checked_rounded_q061⟩, ⟨root120_checked_rounded_q062, root120_checked_rounded_q063⟩, ⟨root120_checked_rounded_q064, root120_checked_rounded_q065⟩, ⟨root120_checked_rounded_q066, root120_checked_rounded_q067⟩, ⟨root120_checked_rounded_q068, root120_checked_rounded_q069⟩, ⟨root120_checked_rounded_q070, root120_checked_rounded_q071⟩, ⟨root120_checked_rounded_q072, root120_checked_rounded_q073⟩, ⟨root120_checked_rounded_q074, root120_checked_rounded_q075⟩, ⟨root120_checked_rounded_q076, root120_checked_rounded_q077⟩, ⟨root120_checked_rounded_q078, root120_checked_rounded_q079⟩, ⟨root120_checked_rounded_q080, root120_checked_rounded_q081⟩, ⟨root120_checked_rounded_q082, root120_checked_rounded_q083⟩, ⟨root120_checked_rounded_q084, root120_checked_rounded_q085⟩, ⟨root120_checked_rounded_q086, root120_checked_rounded_q087⟩, ⟨root120_checked_rounded_q088, root120_checked_rounded_q089⟩, ⟨root120_checked_rounded_q090, root120_checked_rounded_q091⟩, ⟨root120_checked_rounded_q092, root120_checked_rounded_q093⟩, ⟨root120_checked_rounded_q094, root120_checked_rounded_q095⟩, ⟨root120_checked_rounded_q096, root120_checked_rounded_q097⟩], root120_checked_rounded_q098⟩
private theorem root120_checked_rounded_eq : root120_checked_rounded = rounded := by
  simp only [root120_checked_rounded, rounded, root120_checked_rounded_q000_eq, root120_checked_rounded_q001_eq, root120_checked_rounded_q002_eq, root120_checked_rounded_q003_eq, root120_checked_rounded_q004_eq, root120_checked_rounded_q005_eq, root120_checked_rounded_q006_eq, root120_checked_rounded_q007_eq, root120_checked_rounded_q008_eq, root120_checked_rounded_q009_eq, root120_checked_rounded_q010_eq, root120_checked_rounded_q011_eq, root120_checked_rounded_q012_eq, root120_checked_rounded_q013_eq, root120_checked_rounded_q014_eq, root120_checked_rounded_q015_eq, root120_checked_rounded_q016_eq, root120_checked_rounded_q017_eq, root120_checked_rounded_q018_eq, root120_checked_rounded_q019_eq, root120_checked_rounded_q020_eq, root120_checked_rounded_q021_eq, root120_checked_rounded_q022_eq, root120_checked_rounded_q023_eq, root120_checked_rounded_q024_eq, root120_checked_rounded_q025_eq, root120_checked_rounded_q026_eq, root120_checked_rounded_q027_eq, root120_checked_rounded_q028_eq, root120_checked_rounded_q029_eq, root120_checked_rounded_q030_eq, root120_checked_rounded_q031_eq, root120_checked_rounded_q032_eq, root120_checked_rounded_q033_eq, root120_checked_rounded_q034_eq, root120_checked_rounded_q035_eq, root120_checked_rounded_q036_eq, root120_checked_rounded_q037_eq, root120_checked_rounded_q038_eq, root120_checked_rounded_q039_eq, root120_checked_rounded_q040_eq, root120_checked_rounded_q041_eq, root120_checked_rounded_q042_eq, root120_checked_rounded_q043_eq, root120_checked_rounded_q044_eq, root120_checked_rounded_q045_eq, root120_checked_rounded_q046_eq, root120_checked_rounded_q047_eq, root120_checked_rounded_q048_eq, root120_checked_rounded_q049_eq, root120_checked_rounded_q050_eq, root120_checked_rounded_q051_eq, root120_checked_rounded_q052_eq, root120_checked_rounded_q053_eq, root120_checked_rounded_q054_eq, root120_checked_rounded_q055_eq, root120_checked_rounded_q056_eq, root120_checked_rounded_q057_eq, root120_checked_rounded_q058_eq, root120_checked_rounded_q059_eq, root120_checked_rounded_q060_eq, root120_checked_rounded_q061_eq, root120_checked_rounded_q062_eq, root120_checked_rounded_q063_eq, root120_checked_rounded_q064_eq, root120_checked_rounded_q065_eq, root120_checked_rounded_q066_eq, root120_checked_rounded_q067_eq, root120_checked_rounded_q068_eq, root120_checked_rounded_q069_eq, root120_checked_rounded_q070_eq, root120_checked_rounded_q071_eq, root120_checked_rounded_q072_eq, root120_checked_rounded_q073_eq, root120_checked_rounded_q074_eq, root120_checked_rounded_q075_eq, root120_checked_rounded_q076_eq, root120_checked_rounded_q077_eq, root120_checked_rounded_q078_eq, root120_checked_rounded_q079_eq, root120_checked_rounded_q080_eq, root120_checked_rounded_q081_eq, root120_checked_rounded_q082_eq, root120_checked_rounded_q083_eq, root120_checked_rounded_q084_eq, root120_checked_rounded_q085_eq, root120_checked_rounded_q086_eq, root120_checked_rounded_q087_eq, root120_checked_rounded_q088_eq, root120_checked_rounded_q089_eq, root120_checked_rounded_q090_eq, root120_checked_rounded_q091_eq, root120_checked_rounded_q092_eq, root120_checked_rounded_q093_eq, root120_checked_rounded_q094_eq, root120_checked_rounded_q095_eq, root120_checked_rounded_q096_eq, root120_checked_rounded_q097_eq, root120_checked_rounded_q098_eq]

theorem rounded_eq : addConstant.round = rounded := by
  rw [← root120_checked_rounded_eq]
  decide +kernel

theorem model_eq : chunkModel 12 = rounded := by
  unfold chunkModel
  rw [split_eq, ce049, linear_eq, constant_eq, addContour_eq, addLinear_eq, addConstant_eq, rounded_eq]


end Li2Lean.P0.CA.Pinned.ModelState12

end
