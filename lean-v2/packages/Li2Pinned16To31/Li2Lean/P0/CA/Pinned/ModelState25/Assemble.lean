/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root127TermsEq
public import Li2Lean.P0.CA.Pinned.ModelState25.Assemble.Root121Literal000
public import Li2Lean.P0.CA.Pinned.Root120CheckedGcdLiteral
public import Li2Lean.P0.CA.Pinned.ModelState25.Split384
public import Li2Lean.P0.CA.Pinned.ModelState25.Contour000

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.ModelState25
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

theorem split_eq : chunkSplit 25 = s390 := by
  unfold chunkSplit
  rw [terms_eq]
  exact se390

def linear : Model := ⟨[⟨(-46440861097516335730954552137697830123 / 64000000000000000000000000000000000000 : ℚ), (-5805107637189541966369319017212228757 / 8000000000000000000000000000000000000 : ℚ)⟩, ⟨(-693147180559945309417232121458176569 / 1000000000000000000000000000000000000 : ℚ), (-86643397569993163677154015182272071 / 125000000000000000000000000000000000 : ℚ)⟩], (0 / 1 : ℚ)⟩





private def root120_checked_linear : Model := ⟨[⟨root120_checked_linear_q000, root120_checked_linear_q001⟩, ⟨root120_checked_linear_q002, root120_checked_linear_q003⟩], root120_checked_linear_q004⟩
private theorem root120_checked_linear_eq : root120_checked_linear = linear := by
  simp only [root120_checked_linear, linear, root120_checked_linear_q000_eq, root120_checked_linear_q001_eq, root120_checked_linear_q002_eq, root120_checked_linear_q003_eq, root120_checked_linear_q004_eq]

theorem linear_eq : linModel (chunkX0 25) = linear := by
  rw [← root120_checked_linear_eq]
  decide +kernel

def constant : Model := ⟨[⟨(-2407097923981640051957297729582491741138246507368188755009222175569 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ), (-2407097923981640051957297546935746495790517640345873850888007251443 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ)⟩], (0 / 1 : ℚ)⟩



private def root120_checked_constant : Model := ⟨[⟨root120_checked_constant_q000, root120_checked_constant_q001⟩], root120_checked_constant_q002⟩
private theorem root120_checked_constant_eq : root120_checked_constant = constant := by
  simp only [root120_checked_constant, constant, root120_checked_constant_q000_eq, root120_checked_constant_q001_eq, root120_checked_constant_q002_eq]

theorem constant_eq : constModel = constant := by
  rw [← root120_checked_constant_eq]
  decide +kernel

def addContour : Model := ⟨[⟨(-311593761264009910346325702075556414867 / 170141183460469231731687303715884105728 : ℚ), (-623187522512726078473744369575294159167 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-65921792180473668183898940966055555679 / 85070591730234615865843651857942052864 : ℚ), (-263687168713461369716642643785690620057 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-915288750600416257967207453919440999763 / 340282366920938463463374607431768211456 : ℚ), (-114411093825051959214406366150994729663 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-782551012625359804342598440230947918561 / 340282366920938463463374607431768211456 : ℚ), (-6113679786135620686335491591064388391 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(-555012207046637771775976651192183366149 / 42535295865117307932921825928971026432 : ℚ), (-4440097656373101931223487910027170561695 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7196556698460680328095050285081807446531 / 340282366920938463463374607431768211456 : ℚ), (-3598278349230340076285576059052883250343 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-40952836007414970610448967666336438573915 / 340282366920938463463374607431768211456 : ℚ), (-5119104500926871309894552639660172900029 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-22188205422046082916713909593854534290367 / 85070591730234615865843651857942052864 : ℚ), (-44376410844092165783165859000011697077543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-129704681533108343664752671778391173546865 / 85070591730234615865843651857942052864 : ℚ), (-64852340766554171822594405007727100899913 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-1289058257689971602323988461946223701835139 / 340282366920938463463374607431768211456 : ℚ), (-1289058257689971602262349826677943379714329 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1931971481766502652816098004605725888698375 / 85070591730234615865843651857942052864 : ℚ), (-482992870441625663200963416543539876738411 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(-5184869591651093494339658481376817220732211 / 85070591730234615865843651857942052864 : ℚ), (-10369739183302186988659727956913454603741517 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-126788482667754281739545586694885881336743935 / 340282366920938463463374607431768211456 : ℚ), (-31697120666938570434878485017203237199075131 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-89359572065962568976478052119679281849468979 / 85070591730234615865843651857942052864 : ℚ), (-357438288263850275905886337086797359851204923 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1109289566017707606376973277727049269004120057 / 170141183460469231731687303715884105728 : ℚ), (-1109289566017707606376962649637292985286402705 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6470567049005488549657456734739287771535128657 / 340282366920938463463374607431768211456 : ℚ), (-3235283524502744274828719598551212950382936255 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-10163093004884402410523657851817398300917596703 / 85070591730234615865843651857942052864 : ℚ), (-40652372019537609642094616886027773836437256117 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-60761695759623942750390192270672780611838990407 / 170141183460469231731687303715884105728 : ℚ), (-60761695759623942750390186240294922495210796847 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-96393264757203466608074100001601857334236233999 / 42535295865117307932921825928971026432 : ℚ), (-771146118057627732864592789970607150771544581459 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-44620729422248012500613908219345086767658369221355 / 340282366920938463463374607431768211456 : ℚ), (-22310364711124006250306954105483192020816735002569 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(317037941264040421889335908623471 / 170141183460469231731687303715884105728 : ℚ), (634075882535083244956187386257417 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-9152661071118457372834484182299 / 170141183460469231731687303715884105728 : ℚ), (-4576330534094264668200555293529 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-296609773088172265052526796906769 / 340282366920938463463374607431768211456 : ℚ), (-74152443270813999867275421419563 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-66692968011336872849157441520125 / 85070591730234615865843651857942052864 : ℚ), (-33346484005152153013514287860243 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-57092400064557067626270700965785 / 170141183460469231731687303715884105728 : ℚ), (-114184800125609247649164481877159 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(14305158915484713236103714549185 / 340282366920938463463374607431768211456 : ℚ), (7152579459242030645658829132543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16010876017850527205473896664823 / 85070591730234615865843651857942052864 : ℚ), (2001359502311497559463010308035 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(12791614715874205230290942853097 / 85070591730234615865843651857942052864 : ℚ), (6395807358211331799095349167927 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(2064703774634336022560655916639 / 42535295865117307932921825928971026432 : ℚ), (16517630198949303386590682357391 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8944749218033252384961006833523 / 340282366920938463463374607431768211456 : ℚ), (-8944749216432582780888752962059 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15564122767842673582970030801129 / 340282366920938463463374607431768211456 : ℚ), (-7782061383233427217409472224107 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-9251197883816664350449773315881 / 340282366920938463463374607431768211456 : ℚ), (-9251197882633938356160634564633 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-310289535072551823701715207597 / 340282366920938463463374607431768211456 : ℚ), (-19393095878505861609240424137 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(4568723208680584455323460837463 / 340282366920938463463374607431768211456 : ℚ), (2284361604776865059653282782063 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2178083415216586132106023886657 / 170141183460469231731687303715884105728 : ℚ), (2178083415590975218298329865637 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(1420321370152542088399697397919 / 340282366920938463463374607431768211456 : ℚ), (1420321370794644478728214178817 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1375822115821934889595204382977 / 340282366920938463463374607431768211456 : ℚ), (-687911057637630810118666904587 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1051628328947011087168127390227 / 170141183460469231731687303715884105728 : ℚ), (-2103256657426188268797886192429 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-918603494866481995384706211155 / 340282366920938463463374607431768211456 : ℚ), (-459301747237802915334449845785 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-52610890133466035185640780895 / 340282366920938463463374607431768211456 : ℚ), (-52610889805225554969965858555 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-17079904631344760198241381339 / 170141183460469231731687303715884105728 : ℚ), (-8539952249667575651197499917 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(124856975524665047281778174287 / 42535295865117307932921825928971026432 : ℚ), (998855804404114199048438987779 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(799182408591464551629359735729 / 170141183460469231731687303715884105728 : ℚ), (199795602167848181057079308387 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-476287901544391185124574978803 / 340282366920938463463374607431768211456 : ℚ), (-476287901437933575095775605601 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-398265782389137751672967146715 / 85070591730234615865843651857942052864 : ℚ), (-796531564733932017383658452843 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(8288592833498096295549369951 / 42535295865117307932921825928971026432 : ℚ), (66308742715857743808813001085 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(682199850157383380030893112383 / 340282366920938463463374607431768211456 : ℚ), (170549962546274907452019236405 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-23386404611157077376858488711 / 340282366920938463463374607431768211456 : ℚ), (-23386404596662762720498298137 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (54899706910127575388796057421 / 85070591730234615865843651857942052864 : ℚ)⟩



































































































private def root120_checked_addContour : Model := ⟨[⟨root120_checked_addContour_q000, root120_checked_addContour_q001⟩, ⟨root120_checked_addContour_q002, root120_checked_addContour_q003⟩, ⟨root120_checked_addContour_q004, root120_checked_addContour_q005⟩, ⟨root120_checked_addContour_q006, root120_checked_addContour_q007⟩, ⟨root120_checked_addContour_q008, root120_checked_addContour_q009⟩, ⟨root120_checked_addContour_q010, root120_checked_addContour_q011⟩, ⟨root120_checked_addContour_q012, root120_checked_addContour_q013⟩, ⟨root120_checked_addContour_q014, root120_checked_addContour_q015⟩, ⟨root120_checked_addContour_q016, root120_checked_addContour_q017⟩, ⟨root120_checked_addContour_q018, root120_checked_addContour_q019⟩, ⟨root120_checked_addContour_q020, root120_checked_addContour_q021⟩, ⟨root120_checked_addContour_q022, root120_checked_addContour_q023⟩, ⟨root120_checked_addContour_q024, root120_checked_addContour_q025⟩, ⟨root120_checked_addContour_q026, root120_checked_addContour_q027⟩, ⟨root120_checked_addContour_q028, root120_checked_addContour_q029⟩, ⟨root120_checked_addContour_q030, root120_checked_addContour_q031⟩, ⟨root120_checked_addContour_q032, root120_checked_addContour_q033⟩, ⟨root120_checked_addContour_q034, root120_checked_addContour_q035⟩, ⟨root120_checked_addContour_q036, root120_checked_addContour_q037⟩, ⟨root120_checked_addContour_q038, root120_checked_addContour_q039⟩, ⟨root120_checked_addContour_q040, root120_checked_addContour_q041⟩, ⟨root120_checked_addContour_q042, root120_checked_addContour_q043⟩, ⟨root120_checked_addContour_q044, root120_checked_addContour_q045⟩, ⟨root120_checked_addContour_q046, root120_checked_addContour_q047⟩, ⟨root120_checked_addContour_q048, root120_checked_addContour_q049⟩, ⟨root120_checked_addContour_q050, root120_checked_addContour_q051⟩, ⟨root120_checked_addContour_q052, root120_checked_addContour_q053⟩, ⟨root120_checked_addContour_q054, root120_checked_addContour_q055⟩, ⟨root120_checked_addContour_q056, root120_checked_addContour_q057⟩, ⟨root120_checked_addContour_q058, root120_checked_addContour_q059⟩, ⟨root120_checked_addContour_q060, root120_checked_addContour_q061⟩, ⟨root120_checked_addContour_q062, root120_checked_addContour_q063⟩, ⟨root120_checked_addContour_q064, root120_checked_addContour_q065⟩, ⟨root120_checked_addContour_q066, root120_checked_addContour_q067⟩, ⟨root120_checked_addContour_q068, root120_checked_addContour_q069⟩, ⟨root120_checked_addContour_q070, root120_checked_addContour_q071⟩, ⟨root120_checked_addContour_q072, root120_checked_addContour_q073⟩, ⟨root120_checked_addContour_q074, root120_checked_addContour_q075⟩, ⟨root120_checked_addContour_q076, root120_checked_addContour_q077⟩, ⟨root120_checked_addContour_q078, root120_checked_addContour_q079⟩, ⟨root120_checked_addContour_q080, root120_checked_addContour_q081⟩, ⟨root120_checked_addContour_q082, root120_checked_addContour_q083⟩, ⟨root120_checked_addContour_q084, root120_checked_addContour_q085⟩, ⟨root120_checked_addContour_q086, root120_checked_addContour_q087⟩, ⟨root120_checked_addContour_q088, root120_checked_addContour_q089⟩, ⟨root120_checked_addContour_q090, root120_checked_addContour_q091⟩, ⟨root120_checked_addContour_q092, root120_checked_addContour_q093⟩, ⟨root120_checked_addContour_q094, root120_checked_addContour_q095⟩, ⟨root120_checked_addContour_q096, root120_checked_addContour_q097⟩], root120_checked_addContour_q098⟩
private theorem root120_checked_addContour_eq : root120_checked_addContour = addContour := by
  simp only [root120_checked_addContour, addContour, root120_checked_addContour_q000_eq, root120_checked_addContour_q001_eq, root120_checked_addContour_q002_eq, root120_checked_addContour_q003_eq, root120_checked_addContour_q004_eq, root120_checked_addContour_q005_eq, root120_checked_addContour_q006_eq, root120_checked_addContour_q007_eq, root120_checked_addContour_q008_eq, root120_checked_addContour_q009_eq, root120_checked_addContour_q010_eq, root120_checked_addContour_q011_eq, root120_checked_addContour_q012_eq, root120_checked_addContour_q013_eq, root120_checked_addContour_q014_eq, root120_checked_addContour_q015_eq, root120_checked_addContour_q016_eq, root120_checked_addContour_q017_eq, root120_checked_addContour_q018_eq, root120_checked_addContour_q019_eq, root120_checked_addContour_q020_eq, root120_checked_addContour_q021_eq, root120_checked_addContour_q022_eq, root120_checked_addContour_q023_eq, root120_checked_addContour_q024_eq, root120_checked_addContour_q025_eq, root120_checked_addContour_q026_eq, root120_checked_addContour_q027_eq, root120_checked_addContour_q028_eq, root120_checked_addContour_q029_eq, root120_checked_addContour_q030_eq, root120_checked_addContour_q031_eq, root120_checked_addContour_q032_eq, root120_checked_addContour_q033_eq, root120_checked_addContour_q034_eq, root120_checked_addContour_q035_eq, root120_checked_addContour_q036_eq, root120_checked_addContour_q037_eq, root120_checked_addContour_q038_eq, root120_checked_addContour_q039_eq, root120_checked_addContour_q040_eq, root120_checked_addContour_q041_eq, root120_checked_addContour_q042_eq, root120_checked_addContour_q043_eq, root120_checked_addContour_q044_eq, root120_checked_addContour_q045_eq, root120_checked_addContour_q046_eq, root120_checked_addContour_q047_eq, root120_checked_addContour_q048_eq, root120_checked_addContour_q049_eq, root120_checked_addContour_q050_eq, root120_checked_addContour_q051_eq, root120_checked_addContour_q052_eq, root120_checked_addContour_q053_eq, root120_checked_addContour_q054_eq, root120_checked_addContour_q055_eq, root120_checked_addContour_q056_eq, root120_checked_addContour_q057_eq, root120_checked_addContour_q058_eq, root120_checked_addContour_q059_eq, root120_checked_addContour_q060_eq, root120_checked_addContour_q061_eq, root120_checked_addContour_q062_eq, root120_checked_addContour_q063_eq, root120_checked_addContour_q064_eq, root120_checked_addContour_q065_eq, root120_checked_addContour_q066_eq, root120_checked_addContour_q067_eq, root120_checked_addContour_q068_eq, root120_checked_addContour_q069_eq, root120_checked_addContour_q070_eq, root120_checked_addContour_q071_eq, root120_checked_addContour_q072_eq, root120_checked_addContour_q073_eq, root120_checked_addContour_q074_eq, root120_checked_addContour_q075_eq, root120_checked_addContour_q076_eq, root120_checked_addContour_q077_eq, root120_checked_addContour_q078_eq, root120_checked_addContour_q079_eq, root120_checked_addContour_q080_eq, root120_checked_addContour_q081_eq, root120_checked_addContour_q082_eq, root120_checked_addContour_q083_eq, root120_checked_addContour_q084_eq, root120_checked_addContour_q085_eq, root120_checked_addContour_q086_eq, root120_checked_addContour_q087_eq, root120_checked_addContour_q088_eq, root120_checked_addContour_q089_eq, root120_checked_addContour_q090_eq, root120_checked_addContour_q091_eq, root120_checked_addContour_q092_eq, root120_checked_addContour_q093_eq, root120_checked_addContour_q094_eq, root120_checked_addContour_q095_eq, root120_checked_addContour_q096_eq, root120_checked_addContour_q097_eq, root120_checked_addContour_q098_eq]

theorem addContour_eq : s390.model.add c049.1 = addContour := by
  rw [← root120_checked_addContour_eq]
  decide +kernel

def addLinear : Model := ⟨[⟨(-6330879793711421738359143481701445532371917109216444289258240611 / 2475880078570760549798248448000000000000000000000000000000000000 : ℚ), (-12661759587200290236424256640479410780180086767398201847542414159 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ)⟩, ⟨(-1817362979445198895968278181056581915726727727401110708687966831 / 1237940039285380274899124224000000000000000000000000000000000000 : ℚ), (-7269451917658074873246176671088980284265742338397083875047948553 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ)⟩, ⟨(-915288750600416257967207453919440999763 / 340282366920938463463374607431768211456 : ℚ), (-114411093825051959214406366150994729663 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-782551012625359804342598440230947918561 / 340282366920938463463374607431768211456 : ℚ), (-6113679786135620686335491591064388391 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(-555012207046637771775976651192183366149 / 42535295865117307932921825928971026432 : ℚ), (-4440097656373101931223487910027170561695 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7196556698460680328095050285081807446531 / 340282366920938463463374607431768211456 : ℚ), (-3598278349230340076285576059052883250343 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-40952836007414970610448967666336438573915 / 340282366920938463463374607431768211456 : ℚ), (-5119104500926871309894552639660172900029 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-22188205422046082916713909593854534290367 / 85070591730234615865843651857942052864 : ℚ), (-44376410844092165783165859000011697077543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-129704681533108343664752671778391173546865 / 85070591730234615865843651857942052864 : ℚ), (-64852340766554171822594405007727100899913 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-1289058257689971602323988461946223701835139 / 340282366920938463463374607431768211456 : ℚ), (-1289058257689971602262349826677943379714329 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1931971481766502652816098004605725888698375 / 85070591730234615865843651857942052864 : ℚ), (-482992870441625663200963416543539876738411 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(-5184869591651093494339658481376817220732211 / 85070591730234615865843651857942052864 : ℚ), (-10369739183302186988659727956913454603741517 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-126788482667754281739545586694885881336743935 / 340282366920938463463374607431768211456 : ℚ), (-31697120666938570434878485017203237199075131 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-89359572065962568976478052119679281849468979 / 85070591730234615865843651857942052864 : ℚ), (-357438288263850275905886337086797359851204923 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1109289566017707606376973277727049269004120057 / 170141183460469231731687303715884105728 : ℚ), (-1109289566017707606376962649637292985286402705 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6470567049005488549657456734739287771535128657 / 340282366920938463463374607431768211456 : ℚ), (-3235283524502744274828719598551212950382936255 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-10163093004884402410523657851817398300917596703 / 85070591730234615865843651857942052864 : ℚ), (-40652372019537609642094616886027773836437256117 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-60761695759623942750390192270672780611838990407 / 170141183460469231731687303715884105728 : ℚ), (-60761695759623942750390186240294922495210796847 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-96393264757203466608074100001601857334236233999 / 42535295865117307932921825928971026432 : ℚ), (-771146118057627732864592789970607150771544581459 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-44620729422248012500613908219345086767658369221355 / 340282366920938463463374607431768211456 : ℚ), (-22310364711124006250306954105483192020816735002569 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(317037941264040421889335908623471 / 170141183460469231731687303715884105728 : ℚ), (634075882535083244956187386257417 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-9152661071118457372834484182299 / 170141183460469231731687303715884105728 : ℚ), (-4576330534094264668200555293529 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-296609773088172265052526796906769 / 340282366920938463463374607431768211456 : ℚ), (-74152443270813999867275421419563 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-66692968011336872849157441520125 / 85070591730234615865843651857942052864 : ℚ), (-33346484005152153013514287860243 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-57092400064557067626270700965785 / 170141183460469231731687303715884105728 : ℚ), (-114184800125609247649164481877159 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(14305158915484713236103714549185 / 340282366920938463463374607431768211456 : ℚ), (7152579459242030645658829132543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16010876017850527205473896664823 / 85070591730234615865843651857942052864 : ℚ), (2001359502311497559463010308035 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(12791614715874205230290942853097 / 85070591730234615865843651857942052864 : ℚ), (6395807358211331799095349167927 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(2064703774634336022560655916639 / 42535295865117307932921825928971026432 : ℚ), (16517630198949303386590682357391 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8944749218033252384961006833523 / 340282366920938463463374607431768211456 : ℚ), (-8944749216432582780888752962059 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15564122767842673582970030801129 / 340282366920938463463374607431768211456 : ℚ), (-7782061383233427217409472224107 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-9251197883816664350449773315881 / 340282366920938463463374607431768211456 : ℚ), (-9251197882633938356160634564633 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-310289535072551823701715207597 / 340282366920938463463374607431768211456 : ℚ), (-19393095878505861609240424137 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(4568723208680584455323460837463 / 340282366920938463463374607431768211456 : ℚ), (2284361604776865059653282782063 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2178083415216586132106023886657 / 170141183460469231731687303715884105728 : ℚ), (2178083415590975218298329865637 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(1420321370152542088399697397919 / 340282366920938463463374607431768211456 : ℚ), (1420321370794644478728214178817 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1375822115821934889595204382977 / 340282366920938463463374607431768211456 : ℚ), (-687911057637630810118666904587 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1051628328947011087168127390227 / 170141183460469231731687303715884105728 : ℚ), (-2103256657426188268797886192429 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-918603494866481995384706211155 / 340282366920938463463374607431768211456 : ℚ), (-459301747237802915334449845785 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-52610890133466035185640780895 / 340282366920938463463374607431768211456 : ℚ), (-52610889805225554969965858555 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-17079904631344760198241381339 / 170141183460469231731687303715884105728 : ℚ), (-8539952249667575651197499917 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(124856975524665047281778174287 / 42535295865117307932921825928971026432 : ℚ), (998855804404114199048438987779 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(799182408591464551629359735729 / 170141183460469231731687303715884105728 : ℚ), (199795602167848181057079308387 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-476287901544391185124574978803 / 340282366920938463463374607431768211456 : ℚ), (-476287901437933575095775605601 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-398265782389137751672967146715 / 85070591730234615865843651857942052864 : ℚ), (-796531564733932017383658452843 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(8288592833498096295549369951 / 42535295865117307932921825928971026432 : ℚ), (66308742715857743808813001085 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(682199850157383380030893112383 / 340282366920938463463374607431768211456 : ℚ), (170549962546274907452019236405 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-23386404611157077376858488711 / 340282366920938463463374607431768211456 : ℚ), (-23386404596662762720498298137 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (54899706910127575388796057421 / 85070591730234615865843651857942052864 : ℚ)⟩



































































































private def root120_checked_addLinear : Model := ⟨[⟨root120_checked_addLinear_q000, root120_checked_addLinear_q001⟩, ⟨root120_checked_addLinear_q002, root120_checked_addLinear_q003⟩, ⟨root120_checked_addLinear_q004, root120_checked_addLinear_q005⟩, ⟨root120_checked_addLinear_q006, root120_checked_addLinear_q007⟩, ⟨root120_checked_addLinear_q008, root120_checked_addLinear_q009⟩, ⟨root120_checked_addLinear_q010, root120_checked_addLinear_q011⟩, ⟨root120_checked_addLinear_q012, root120_checked_addLinear_q013⟩, ⟨root120_checked_addLinear_q014, root120_checked_addLinear_q015⟩, ⟨root120_checked_addLinear_q016, root120_checked_addLinear_q017⟩, ⟨root120_checked_addLinear_q018, root120_checked_addLinear_q019⟩, ⟨root120_checked_addLinear_q020, root120_checked_addLinear_q021⟩, ⟨root120_checked_addLinear_q022, root120_checked_addLinear_q023⟩, ⟨root120_checked_addLinear_q024, root120_checked_addLinear_q025⟩, ⟨root120_checked_addLinear_q026, root120_checked_addLinear_q027⟩, ⟨root120_checked_addLinear_q028, root120_checked_addLinear_q029⟩, ⟨root120_checked_addLinear_q030, root120_checked_addLinear_q031⟩, ⟨root120_checked_addLinear_q032, root120_checked_addLinear_q033⟩, ⟨root120_checked_addLinear_q034, root120_checked_addLinear_q035⟩, ⟨root120_checked_addLinear_q036, root120_checked_addLinear_q037⟩, ⟨root120_checked_addLinear_q038, root120_checked_addLinear_q039⟩, ⟨root120_checked_addLinear_q040, root120_checked_addLinear_q041⟩, ⟨root120_checked_addLinear_q042, root120_checked_addLinear_q043⟩, ⟨root120_checked_addLinear_q044, root120_checked_addLinear_q045⟩, ⟨root120_checked_addLinear_q046, root120_checked_addLinear_q047⟩, ⟨root120_checked_addLinear_q048, root120_checked_addLinear_q049⟩, ⟨root120_checked_addLinear_q050, root120_checked_addLinear_q051⟩, ⟨root120_checked_addLinear_q052, root120_checked_addLinear_q053⟩, ⟨root120_checked_addLinear_q054, root120_checked_addLinear_q055⟩, ⟨root120_checked_addLinear_q056, root120_checked_addLinear_q057⟩, ⟨root120_checked_addLinear_q058, root120_checked_addLinear_q059⟩, ⟨root120_checked_addLinear_q060, root120_checked_addLinear_q061⟩, ⟨root120_checked_addLinear_q062, root120_checked_addLinear_q063⟩, ⟨root120_checked_addLinear_q064, root120_checked_addLinear_q065⟩, ⟨root120_checked_addLinear_q066, root120_checked_addLinear_q067⟩, ⟨root120_checked_addLinear_q068, root120_checked_addLinear_q069⟩, ⟨root120_checked_addLinear_q070, root120_checked_addLinear_q071⟩, ⟨root120_checked_addLinear_q072, root120_checked_addLinear_q073⟩, ⟨root120_checked_addLinear_q074, root120_checked_addLinear_q075⟩, ⟨root120_checked_addLinear_q076, root120_checked_addLinear_q077⟩, ⟨root120_checked_addLinear_q078, root120_checked_addLinear_q079⟩, ⟨root120_checked_addLinear_q080, root120_checked_addLinear_q081⟩, ⟨root120_checked_addLinear_q082, root120_checked_addLinear_q083⟩, ⟨root120_checked_addLinear_q084, root120_checked_addLinear_q085⟩, ⟨root120_checked_addLinear_q086, root120_checked_addLinear_q087⟩, ⟨root120_checked_addLinear_q088, root120_checked_addLinear_q089⟩, ⟨root120_checked_addLinear_q090, root120_checked_addLinear_q091⟩, ⟨root120_checked_addLinear_q092, root120_checked_addLinear_q093⟩, ⟨root120_checked_addLinear_q094, root120_checked_addLinear_q095⟩, ⟨root120_checked_addLinear_q096, root120_checked_addLinear_q097⟩], root120_checked_addLinear_q098⟩
private theorem root120_checked_addLinear_eq : root120_checked_addLinear = addLinear := by
  simp only [root120_checked_addLinear, addLinear, root120_checked_addLinear_q000_eq, root120_checked_addLinear_q001_eq, root120_checked_addLinear_q002_eq, root120_checked_addLinear_q003_eq, root120_checked_addLinear_q004_eq, root120_checked_addLinear_q005_eq, root120_checked_addLinear_q006_eq, root120_checked_addLinear_q007_eq, root120_checked_addLinear_q008_eq, root120_checked_addLinear_q009_eq, root120_checked_addLinear_q010_eq, root120_checked_addLinear_q011_eq, root120_checked_addLinear_q012_eq, root120_checked_addLinear_q013_eq, root120_checked_addLinear_q014_eq, root120_checked_addLinear_q015_eq, root120_checked_addLinear_q016_eq, root120_checked_addLinear_q017_eq, root120_checked_addLinear_q018_eq, root120_checked_addLinear_q019_eq, root120_checked_addLinear_q020_eq, root120_checked_addLinear_q021_eq, root120_checked_addLinear_q022_eq, root120_checked_addLinear_q023_eq, root120_checked_addLinear_q024_eq, root120_checked_addLinear_q025_eq, root120_checked_addLinear_q026_eq, root120_checked_addLinear_q027_eq, root120_checked_addLinear_q028_eq, root120_checked_addLinear_q029_eq, root120_checked_addLinear_q030_eq, root120_checked_addLinear_q031_eq, root120_checked_addLinear_q032_eq, root120_checked_addLinear_q033_eq, root120_checked_addLinear_q034_eq, root120_checked_addLinear_q035_eq, root120_checked_addLinear_q036_eq, root120_checked_addLinear_q037_eq, root120_checked_addLinear_q038_eq, root120_checked_addLinear_q039_eq, root120_checked_addLinear_q040_eq, root120_checked_addLinear_q041_eq, root120_checked_addLinear_q042_eq, root120_checked_addLinear_q043_eq, root120_checked_addLinear_q044_eq, root120_checked_addLinear_q045_eq, root120_checked_addLinear_q046_eq, root120_checked_addLinear_q047_eq, root120_checked_addLinear_q048_eq, root120_checked_addLinear_q049_eq, root120_checked_addLinear_q050_eq, root120_checked_addLinear_q051_eq, root120_checked_addLinear_q052_eq, root120_checked_addLinear_q053_eq, root120_checked_addLinear_q054_eq, root120_checked_addLinear_q055_eq, root120_checked_addLinear_q056_eq, root120_checked_addLinear_q057_eq, root120_checked_addLinear_q058_eq, root120_checked_addLinear_q059_eq, root120_checked_addLinear_q060_eq, root120_checked_addLinear_q061_eq, root120_checked_addLinear_q062_eq, root120_checked_addLinear_q063_eq, root120_checked_addLinear_q064_eq, root120_checked_addLinear_q065_eq, root120_checked_addLinear_q066_eq, root120_checked_addLinear_q067_eq, root120_checked_addLinear_q068_eq, root120_checked_addLinear_q069_eq, root120_checked_addLinear_q070_eq, root120_checked_addLinear_q071_eq, root120_checked_addLinear_q072_eq, root120_checked_addLinear_q073_eq, root120_checked_addLinear_q074_eq, root120_checked_addLinear_q075_eq, root120_checked_addLinear_q076_eq, root120_checked_addLinear_q077_eq, root120_checked_addLinear_q078_eq, root120_checked_addLinear_q079_eq, root120_checked_addLinear_q080_eq, root120_checked_addLinear_q081_eq, root120_checked_addLinear_q082_eq, root120_checked_addLinear_q083_eq, root120_checked_addLinear_q084_eq, root120_checked_addLinear_q085_eq, root120_checked_addLinear_q086_eq, root120_checked_addLinear_q087_eq, root120_checked_addLinear_q088_eq, root120_checked_addLinear_q089_eq, root120_checked_addLinear_q090_eq, root120_checked_addLinear_q091_eq, root120_checked_addLinear_q092_eq, root120_checked_addLinear_q093_eq, root120_checked_addLinear_q094_eq, root120_checked_addLinear_q095_eq, root120_checked_addLinear_q096_eq, root120_checked_addLinear_q097_eq, root120_checked_addLinear_q098_eq]

theorem addLinear_eq : addContour.add linear = addLinear := by
  rw [← root120_checked_addLinear_eq]
  decide +kernel

def addConstant : Model := ⟨[⟨(-8889918832742135912037060654844771966287089627205827707209660561233 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ), (-8889918832628188653006516946861204815242722065253753196829723300851 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ)⟩, ⟨(-1817362979445198895968278181056581915726727727401110708687966831 / 1237940039285380274899124224000000000000000000000000000000000000 : ℚ), (-7269451917658074873246176671088980284265742338397083875047948553 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ)⟩, ⟨(-915288750600416257967207453919440999763 / 340282366920938463463374607431768211456 : ℚ), (-114411093825051959214406366150994729663 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-782551012625359804342598440230947918561 / 340282366920938463463374607431768211456 : ℚ), (-6113679786135620686335491591064388391 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(-555012207046637771775976651192183366149 / 42535295865117307932921825928971026432 : ℚ), (-4440097656373101931223487910027170561695 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7196556698460680328095050285081807446531 / 340282366920938463463374607431768211456 : ℚ), (-3598278349230340076285576059052883250343 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-40952836007414970610448967666336438573915 / 340282366920938463463374607431768211456 : ℚ), (-5119104500926871309894552639660172900029 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-22188205422046082916713909593854534290367 / 85070591730234615865843651857942052864 : ℚ), (-44376410844092165783165859000011697077543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-129704681533108343664752671778391173546865 / 85070591730234615865843651857942052864 : ℚ), (-64852340766554171822594405007727100899913 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-1289058257689971602323988461946223701835139 / 340282366920938463463374607431768211456 : ℚ), (-1289058257689971602262349826677943379714329 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1931971481766502652816098004605725888698375 / 85070591730234615865843651857942052864 : ℚ), (-482992870441625663200963416543539876738411 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(-5184869591651093494339658481376817220732211 / 85070591730234615865843651857942052864 : ℚ), (-10369739183302186988659727956913454603741517 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-126788482667754281739545586694885881336743935 / 340282366920938463463374607431768211456 : ℚ), (-31697120666938570434878485017203237199075131 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-89359572065962568976478052119679281849468979 / 85070591730234615865843651857942052864 : ℚ), (-357438288263850275905886337086797359851204923 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1109289566017707606376973277727049269004120057 / 170141183460469231731687303715884105728 : ℚ), (-1109289566017707606376962649637292985286402705 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6470567049005488549657456734739287771535128657 / 340282366920938463463374607431768211456 : ℚ), (-3235283524502744274828719598551212950382936255 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-10163093004884402410523657851817398300917596703 / 85070591730234615865843651857942052864 : ℚ), (-40652372019537609642094616886027773836437256117 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-60761695759623942750390192270672780611838990407 / 170141183460469231731687303715884105728 : ℚ), (-60761695759623942750390186240294922495210796847 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-96393264757203466608074100001601857334236233999 / 42535295865117307932921825928971026432 : ℚ), (-771146118057627732864592789970607150771544581459 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-44620729422248012500613908219345086767658369221355 / 340282366920938463463374607431768211456 : ℚ), (-22310364711124006250306954105483192020816735002569 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(317037941264040421889335908623471 / 170141183460469231731687303715884105728 : ℚ), (634075882535083244956187386257417 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-9152661071118457372834484182299 / 170141183460469231731687303715884105728 : ℚ), (-4576330534094264668200555293529 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-296609773088172265052526796906769 / 340282366920938463463374607431768211456 : ℚ), (-74152443270813999867275421419563 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-66692968011336872849157441520125 / 85070591730234615865843651857942052864 : ℚ), (-33346484005152153013514287860243 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-57092400064557067626270700965785 / 170141183460469231731687303715884105728 : ℚ), (-114184800125609247649164481877159 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(14305158915484713236103714549185 / 340282366920938463463374607431768211456 : ℚ), (7152579459242030645658829132543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16010876017850527205473896664823 / 85070591730234615865843651857942052864 : ℚ), (2001359502311497559463010308035 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(12791614715874205230290942853097 / 85070591730234615865843651857942052864 : ℚ), (6395807358211331799095349167927 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(2064703774634336022560655916639 / 42535295865117307932921825928971026432 : ℚ), (16517630198949303386590682357391 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8944749218033252384961006833523 / 340282366920938463463374607431768211456 : ℚ), (-8944749216432582780888752962059 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15564122767842673582970030801129 / 340282366920938463463374607431768211456 : ℚ), (-7782061383233427217409472224107 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-9251197883816664350449773315881 / 340282366920938463463374607431768211456 : ℚ), (-9251197882633938356160634564633 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-310289535072551823701715207597 / 340282366920938463463374607431768211456 : ℚ), (-19393095878505861609240424137 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(4568723208680584455323460837463 / 340282366920938463463374607431768211456 : ℚ), (2284361604776865059653282782063 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2178083415216586132106023886657 / 170141183460469231731687303715884105728 : ℚ), (2178083415590975218298329865637 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(1420321370152542088399697397919 / 340282366920938463463374607431768211456 : ℚ), (1420321370794644478728214178817 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1375822115821934889595204382977 / 340282366920938463463374607431768211456 : ℚ), (-687911057637630810118666904587 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1051628328947011087168127390227 / 170141183460469231731687303715884105728 : ℚ), (-2103256657426188268797886192429 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-918603494866481995384706211155 / 340282366920938463463374607431768211456 : ℚ), (-459301747237802915334449845785 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-52610890133466035185640780895 / 340282366920938463463374607431768211456 : ℚ), (-52610889805225554969965858555 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-17079904631344760198241381339 / 170141183460469231731687303715884105728 : ℚ), (-8539952249667575651197499917 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(124856975524665047281778174287 / 42535295865117307932921825928971026432 : ℚ), (998855804404114199048438987779 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(799182408591464551629359735729 / 170141183460469231731687303715884105728 : ℚ), (199795602167848181057079308387 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-476287901544391185124574978803 / 340282366920938463463374607431768211456 : ℚ), (-476287901437933575095775605601 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-398265782389137751672967146715 / 85070591730234615865843651857942052864 : ℚ), (-796531564733932017383658452843 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(8288592833498096295549369951 / 42535295865117307932921825928971026432 : ℚ), (66308742715857743808813001085 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(682199850157383380030893112383 / 340282366920938463463374607431768211456 : ℚ), (170549962546274907452019236405 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-23386404611157077376858488711 / 340282366920938463463374607431768211456 : ℚ), (-23386404596662762720498298137 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (54899706910127575388796057421 / 85070591730234615865843651857942052864 : ℚ)⟩



































































































private def root120_checked_addConstant : Model := ⟨[⟨root120_checked_addConstant_q000, root120_checked_addConstant_q001⟩, ⟨root120_checked_addConstant_q002, root120_checked_addConstant_q003⟩, ⟨root120_checked_addConstant_q004, root120_checked_addConstant_q005⟩, ⟨root120_checked_addConstant_q006, root120_checked_addConstant_q007⟩, ⟨root120_checked_addConstant_q008, root120_checked_addConstant_q009⟩, ⟨root120_checked_addConstant_q010, root120_checked_addConstant_q011⟩, ⟨root120_checked_addConstant_q012, root120_checked_addConstant_q013⟩, ⟨root120_checked_addConstant_q014, root120_checked_addConstant_q015⟩, ⟨root120_checked_addConstant_q016, root120_checked_addConstant_q017⟩, ⟨root120_checked_addConstant_q018, root120_checked_addConstant_q019⟩, ⟨root120_checked_addConstant_q020, root120_checked_addConstant_q021⟩, ⟨root120_checked_addConstant_q022, root120_checked_addConstant_q023⟩, ⟨root120_checked_addConstant_q024, root120_checked_addConstant_q025⟩, ⟨root120_checked_addConstant_q026, root120_checked_addConstant_q027⟩, ⟨root120_checked_addConstant_q028, root120_checked_addConstant_q029⟩, ⟨root120_checked_addConstant_q030, root120_checked_addConstant_q031⟩, ⟨root120_checked_addConstant_q032, root120_checked_addConstant_q033⟩, ⟨root120_checked_addConstant_q034, root120_checked_addConstant_q035⟩, ⟨root120_checked_addConstant_q036, root120_checked_addConstant_q037⟩, ⟨root120_checked_addConstant_q038, root120_checked_addConstant_q039⟩, ⟨root120_checked_addConstant_q040, root120_checked_addConstant_q041⟩, ⟨root120_checked_addConstant_q042, root120_checked_addConstant_q043⟩, ⟨root120_checked_addConstant_q044, root120_checked_addConstant_q045⟩, ⟨root120_checked_addConstant_q046, root120_checked_addConstant_q047⟩, ⟨root120_checked_addConstant_q048, root120_checked_addConstant_q049⟩, ⟨root120_checked_addConstant_q050, root120_checked_addConstant_q051⟩, ⟨root120_checked_addConstant_q052, root120_checked_addConstant_q053⟩, ⟨root120_checked_addConstant_q054, root120_checked_addConstant_q055⟩, ⟨root120_checked_addConstant_q056, root120_checked_addConstant_q057⟩, ⟨root120_checked_addConstant_q058, root120_checked_addConstant_q059⟩, ⟨root120_checked_addConstant_q060, root120_checked_addConstant_q061⟩, ⟨root120_checked_addConstant_q062, root120_checked_addConstant_q063⟩, ⟨root120_checked_addConstant_q064, root120_checked_addConstant_q065⟩, ⟨root120_checked_addConstant_q066, root120_checked_addConstant_q067⟩, ⟨root120_checked_addConstant_q068, root120_checked_addConstant_q069⟩, ⟨root120_checked_addConstant_q070, root120_checked_addConstant_q071⟩, ⟨root120_checked_addConstant_q072, root120_checked_addConstant_q073⟩, ⟨root120_checked_addConstant_q074, root120_checked_addConstant_q075⟩, ⟨root120_checked_addConstant_q076, root120_checked_addConstant_q077⟩, ⟨root120_checked_addConstant_q078, root120_checked_addConstant_q079⟩, ⟨root120_checked_addConstant_q080, root120_checked_addConstant_q081⟩, ⟨root120_checked_addConstant_q082, root120_checked_addConstant_q083⟩, ⟨root120_checked_addConstant_q084, root120_checked_addConstant_q085⟩, ⟨root120_checked_addConstant_q086, root120_checked_addConstant_q087⟩, ⟨root120_checked_addConstant_q088, root120_checked_addConstant_q089⟩, ⟨root120_checked_addConstant_q090, root120_checked_addConstant_q091⟩, ⟨root120_checked_addConstant_q092, root120_checked_addConstant_q093⟩, ⟨root120_checked_addConstant_q094, root120_checked_addConstant_q095⟩, ⟨root120_checked_addConstant_q096, root120_checked_addConstant_q097⟩], root120_checked_addConstant_q098⟩
private theorem root120_checked_addConstant_eq : root120_checked_addConstant = addConstant := by
  simp only [root120_checked_addConstant, addConstant, root120_checked_addConstant_q000_eq, root120_checked_addConstant_q001_eq, root120_checked_addConstant_q002_eq, root120_checked_addConstant_q003_eq, root120_checked_addConstant_q004_eq, root120_checked_addConstant_q005_eq, root120_checked_addConstant_q006_eq, root120_checked_addConstant_q007_eq, root120_checked_addConstant_q008_eq, root120_checked_addConstant_q009_eq, root120_checked_addConstant_q010_eq, root120_checked_addConstant_q011_eq, root120_checked_addConstant_q012_eq, root120_checked_addConstant_q013_eq, root120_checked_addConstant_q014_eq, root120_checked_addConstant_q015_eq, root120_checked_addConstant_q016_eq, root120_checked_addConstant_q017_eq, root120_checked_addConstant_q018_eq, root120_checked_addConstant_q019_eq, root120_checked_addConstant_q020_eq, root120_checked_addConstant_q021_eq, root120_checked_addConstant_q022_eq, root120_checked_addConstant_q023_eq, root120_checked_addConstant_q024_eq, root120_checked_addConstant_q025_eq, root120_checked_addConstant_q026_eq, root120_checked_addConstant_q027_eq, root120_checked_addConstant_q028_eq, root120_checked_addConstant_q029_eq, root120_checked_addConstant_q030_eq, root120_checked_addConstant_q031_eq, root120_checked_addConstant_q032_eq, root120_checked_addConstant_q033_eq, root120_checked_addConstant_q034_eq, root120_checked_addConstant_q035_eq, root120_checked_addConstant_q036_eq, root120_checked_addConstant_q037_eq, root120_checked_addConstant_q038_eq, root120_checked_addConstant_q039_eq, root120_checked_addConstant_q040_eq, root120_checked_addConstant_q041_eq, root120_checked_addConstant_q042_eq, root120_checked_addConstant_q043_eq, root120_checked_addConstant_q044_eq, root120_checked_addConstant_q045_eq, root120_checked_addConstant_q046_eq, root120_checked_addConstant_q047_eq, root120_checked_addConstant_q048_eq, root120_checked_addConstant_q049_eq, root120_checked_addConstant_q050_eq, root120_checked_addConstant_q051_eq, root120_checked_addConstant_q052_eq, root120_checked_addConstant_q053_eq, root120_checked_addConstant_q054_eq, root120_checked_addConstant_q055_eq, root120_checked_addConstant_q056_eq, root120_checked_addConstant_q057_eq, root120_checked_addConstant_q058_eq, root120_checked_addConstant_q059_eq, root120_checked_addConstant_q060_eq, root120_checked_addConstant_q061_eq, root120_checked_addConstant_q062_eq, root120_checked_addConstant_q063_eq, root120_checked_addConstant_q064_eq, root120_checked_addConstant_q065_eq, root120_checked_addConstant_q066_eq, root120_checked_addConstant_q067_eq, root120_checked_addConstant_q068_eq, root120_checked_addConstant_q069_eq, root120_checked_addConstant_q070_eq, root120_checked_addConstant_q071_eq, root120_checked_addConstant_q072_eq, root120_checked_addConstant_q073_eq, root120_checked_addConstant_q074_eq, root120_checked_addConstant_q075_eq, root120_checked_addConstant_q076_eq, root120_checked_addConstant_q077_eq, root120_checked_addConstant_q078_eq, root120_checked_addConstant_q079_eq, root120_checked_addConstant_q080_eq, root120_checked_addConstant_q081_eq, root120_checked_addConstant_q082_eq, root120_checked_addConstant_q083_eq, root120_checked_addConstant_q084_eq, root120_checked_addConstant_q085_eq, root120_checked_addConstant_q086_eq, root120_checked_addConstant_q087_eq, root120_checked_addConstant_q088_eq, root120_checked_addConstant_q089_eq, root120_checked_addConstant_q090_eq, root120_checked_addConstant_q091_eq, root120_checked_addConstant_q092_eq, root120_checked_addConstant_q093_eq, root120_checked_addConstant_q094_eq, root120_checked_addConstant_q095_eq, root120_checked_addConstant_q096_eq, root120_checked_addConstant_q097_eq, root120_checked_addConstant_q098_eq]

theorem addConstant_eq : addLinear.add constant = addConstant := by
  rw [← root120_checked_addConstant_eq]
  decide +kernel

def rounded : Model := ⟨[⟨(-596592353917530745990411066445728742997 / 170141183460469231731687303715884105728 : ℚ), (-298296176954941937440478768450301910411 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-249776465973703983436769953314188353715 / 170141183460469231731687303715884105728 : ℚ), (-249776465969487331927293393274922552215 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-915288750600416257967207453919440999763 / 340282366920938463463374607431768211456 : ℚ), (-114411093825051959214406366150994729663 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-782551012625359804342598440230947918561 / 340282366920938463463374607431768211456 : ℚ), (-6113679786135620686335491591064388391 / 2658455991569831745807614120560689152 : ℚ)⟩, ⟨(-555012207046637771775976651192183366149 / 42535295865117307932921825928971026432 : ℚ), (-4440097656373101931223487910027170561695 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-7196556698460680328095050285081807446531 / 340282366920938463463374607431768211456 : ℚ), (-3598278349230340076285576059052883250343 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-40952836007414970610448967666336438573915 / 340282366920938463463374607431768211456 : ℚ), (-5119104500926871309894552639660172900029 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-22188205422046082916713909593854534290367 / 85070591730234615865843651857942052864 : ℚ), (-44376410844092165783165859000011697077543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-129704681533108343664752671778391173546865 / 85070591730234615865843651857942052864 : ℚ), (-64852340766554171822594405007727100899913 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-1289058257689971602323988461946223701835139 / 340282366920938463463374607431768211456 : ℚ), (-1289058257689971602262349826677943379714329 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1931971481766502652816098004605725888698375 / 85070591730234615865843651857942052864 : ℚ), (-482992870441625663200963416543539876738411 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(-5184869591651093494339658481376817220732211 / 85070591730234615865843651857942052864 : ℚ), (-10369739183302186988659727956913454603741517 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-126788482667754281739545586694885881336743935 / 340282366920938463463374607431768211456 : ℚ), (-31697120666938570434878485017203237199075131 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-89359572065962568976478052119679281849468979 / 85070591730234615865843651857942052864 : ℚ), (-357438288263850275905886337086797359851204923 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1109289566017707606376973277727049269004120057 / 170141183460469231731687303715884105728 : ℚ), (-1109289566017707606376962649637292985286402705 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-6470567049005488549657456734739287771535128657 / 340282366920938463463374607431768211456 : ℚ), (-3235283524502744274828719598551212950382936255 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-10163093004884402410523657851817398300917596703 / 85070591730234615865843651857942052864 : ℚ), (-40652372019537609642094616886027773836437256117 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-60761695759623942750390192270672780611838990407 / 170141183460469231731687303715884105728 : ℚ), (-60761695759623942750390186240294922495210796847 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-96393264757203466608074100001601857334236233999 / 42535295865117307932921825928971026432 : ℚ), (-771146118057627732864592789970607150771544581459 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-44620729422248012500613908219345086767658369221355 / 340282366920938463463374607431768211456 : ℚ), (-22310364711124006250306954105483192020816735002569 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(317037941264040421889335908623471 / 170141183460469231731687303715884105728 : ℚ), (634075882535083244956187386257417 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-9152661071118457372834484182299 / 170141183460469231731687303715884105728 : ℚ), (-4576330534094264668200555293529 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-296609773088172265052526796906769 / 340282366920938463463374607431768211456 : ℚ), (-74152443270813999867275421419563 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-66692968011336872849157441520125 / 85070591730234615865843651857942052864 : ℚ), (-33346484005152153013514287860243 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-57092400064557067626270700965785 / 170141183460469231731687303715884105728 : ℚ), (-114184800125609247649164481877159 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(14305158915484713236103714549185 / 340282366920938463463374607431768211456 : ℚ), (7152579459242030645658829132543 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(16010876017850527205473896664823 / 85070591730234615865843651857942052864 : ℚ), (2001359502311497559463010308035 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(12791614715874205230290942853097 / 85070591730234615865843651857942052864 : ℚ), (6395807358211331799095349167927 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(2064703774634336022560655916639 / 42535295865117307932921825928971026432 : ℚ), (16517630198949303386590682357391 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-8944749218033252384961006833523 / 340282366920938463463374607431768211456 : ℚ), (-8944749216432582780888752962059 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15564122767842673582970030801129 / 340282366920938463463374607431768211456 : ℚ), (-7782061383233427217409472224107 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-9251197883816664350449773315881 / 340282366920938463463374607431768211456 : ℚ), (-9251197882633938356160634564633 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-310289535072551823701715207597 / 340282366920938463463374607431768211456 : ℚ), (-19393095878505861609240424137 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(4568723208680584455323460837463 / 340282366920938463463374607431768211456 : ℚ), (2284361604776865059653282782063 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(2178083415216586132106023886657 / 170141183460469231731687303715884105728 : ℚ), (2178083415590975218298329865637 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(1420321370152542088399697397919 / 340282366920938463463374607431768211456 : ℚ), (1420321370794644478728214178817 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1375822115821934889595204382977 / 340282366920938463463374607431768211456 : ℚ), (-687911057637630810118666904587 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1051628328947011087168127390227 / 170141183460469231731687303715884105728 : ℚ), (-2103256657426188268797886192429 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-918603494866481995384706211155 / 340282366920938463463374607431768211456 : ℚ), (-459301747237802915334449845785 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-52610890133466035185640780895 / 340282366920938463463374607431768211456 : ℚ), (-52610889805225554969965858555 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-17079904631344760198241381339 / 170141183460469231731687303715884105728 : ℚ), (-8539952249667575651197499917 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(124856975524665047281778174287 / 42535295865117307932921825928971026432 : ℚ), (998855804404114199048438987779 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(799182408591464551629359735729 / 170141183460469231731687303715884105728 : ℚ), (199795602167848181057079308387 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-476287901544391185124574978803 / 340282366920938463463374607431768211456 : ℚ), (-476287901437933575095775605601 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-398265782389137751672967146715 / 85070591730234615865843651857942052864 : ℚ), (-796531564733932017383658452843 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(8288592833498096295549369951 / 42535295865117307932921825928971026432 : ℚ), (66308742715857743808813001085 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(682199850157383380030893112383 / 340282366920938463463374607431768211456 : ℚ), (170549962546274907452019236405 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-23386404611157077376858488711 / 340282366920938463463374607431768211456 : ℚ), (-23386404596662762720498298137 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (54899706910127575388796057421 / 85070591730234615865843651857942052864 : ℚ)⟩



































































































private def root120_checked_rounded : Model := ⟨[⟨root120_checked_rounded_q000, root120_checked_rounded_q001⟩, ⟨root120_checked_rounded_q002, root120_checked_rounded_q003⟩, ⟨root120_checked_rounded_q004, root120_checked_rounded_q005⟩, ⟨root120_checked_rounded_q006, root120_checked_rounded_q007⟩, ⟨root120_checked_rounded_q008, root120_checked_rounded_q009⟩, ⟨root120_checked_rounded_q010, root120_checked_rounded_q011⟩, ⟨root120_checked_rounded_q012, root120_checked_rounded_q013⟩, ⟨root120_checked_rounded_q014, root120_checked_rounded_q015⟩, ⟨root120_checked_rounded_q016, root120_checked_rounded_q017⟩, ⟨root120_checked_rounded_q018, root120_checked_rounded_q019⟩, ⟨root120_checked_rounded_q020, root120_checked_rounded_q021⟩, ⟨root120_checked_rounded_q022, root120_checked_rounded_q023⟩, ⟨root120_checked_rounded_q024, root120_checked_rounded_q025⟩, ⟨root120_checked_rounded_q026, root120_checked_rounded_q027⟩, ⟨root120_checked_rounded_q028, root120_checked_rounded_q029⟩, ⟨root120_checked_rounded_q030, root120_checked_rounded_q031⟩, ⟨root120_checked_rounded_q032, root120_checked_rounded_q033⟩, ⟨root120_checked_rounded_q034, root120_checked_rounded_q035⟩, ⟨root120_checked_rounded_q036, root120_checked_rounded_q037⟩, ⟨root120_checked_rounded_q038, root120_checked_rounded_q039⟩, ⟨root120_checked_rounded_q040, root120_checked_rounded_q041⟩, ⟨root120_checked_rounded_q042, root120_checked_rounded_q043⟩, ⟨root120_checked_rounded_q044, root120_checked_rounded_q045⟩, ⟨root120_checked_rounded_q046, root120_checked_rounded_q047⟩, ⟨root120_checked_rounded_q048, root120_checked_rounded_q049⟩, ⟨root120_checked_rounded_q050, root120_checked_rounded_q051⟩, ⟨root120_checked_rounded_q052, root120_checked_rounded_q053⟩, ⟨root120_checked_rounded_q054, root120_checked_rounded_q055⟩, ⟨root120_checked_rounded_q056, root120_checked_rounded_q057⟩, ⟨root120_checked_rounded_q058, root120_checked_rounded_q059⟩, ⟨root120_checked_rounded_q060, root120_checked_rounded_q061⟩, ⟨root120_checked_rounded_q062, root120_checked_rounded_q063⟩, ⟨root120_checked_rounded_q064, root120_checked_rounded_q065⟩, ⟨root120_checked_rounded_q066, root120_checked_rounded_q067⟩, ⟨root120_checked_rounded_q068, root120_checked_rounded_q069⟩, ⟨root120_checked_rounded_q070, root120_checked_rounded_q071⟩, ⟨root120_checked_rounded_q072, root120_checked_rounded_q073⟩, ⟨root120_checked_rounded_q074, root120_checked_rounded_q075⟩, ⟨root120_checked_rounded_q076, root120_checked_rounded_q077⟩, ⟨root120_checked_rounded_q078, root120_checked_rounded_q079⟩, ⟨root120_checked_rounded_q080, root120_checked_rounded_q081⟩, ⟨root120_checked_rounded_q082, root120_checked_rounded_q083⟩, ⟨root120_checked_rounded_q084, root120_checked_rounded_q085⟩, ⟨root120_checked_rounded_q086, root120_checked_rounded_q087⟩, ⟨root120_checked_rounded_q088, root120_checked_rounded_q089⟩, ⟨root120_checked_rounded_q090, root120_checked_rounded_q091⟩, ⟨root120_checked_rounded_q092, root120_checked_rounded_q093⟩, ⟨root120_checked_rounded_q094, root120_checked_rounded_q095⟩, ⟨root120_checked_rounded_q096, root120_checked_rounded_q097⟩], root120_checked_rounded_q098⟩
private theorem root120_checked_rounded_eq : root120_checked_rounded = rounded := by
  simp only [root120_checked_rounded, rounded, root120_checked_rounded_q000_eq, root120_checked_rounded_q001_eq, root120_checked_rounded_q002_eq, root120_checked_rounded_q003_eq, root120_checked_rounded_q004_eq, root120_checked_rounded_q005_eq, root120_checked_rounded_q006_eq, root120_checked_rounded_q007_eq, root120_checked_rounded_q008_eq, root120_checked_rounded_q009_eq, root120_checked_rounded_q010_eq, root120_checked_rounded_q011_eq, root120_checked_rounded_q012_eq, root120_checked_rounded_q013_eq, root120_checked_rounded_q014_eq, root120_checked_rounded_q015_eq, root120_checked_rounded_q016_eq, root120_checked_rounded_q017_eq, root120_checked_rounded_q018_eq, root120_checked_rounded_q019_eq, root120_checked_rounded_q020_eq, root120_checked_rounded_q021_eq, root120_checked_rounded_q022_eq, root120_checked_rounded_q023_eq, root120_checked_rounded_q024_eq, root120_checked_rounded_q025_eq, root120_checked_rounded_q026_eq, root120_checked_rounded_q027_eq, root120_checked_rounded_q028_eq, root120_checked_rounded_q029_eq, root120_checked_rounded_q030_eq, root120_checked_rounded_q031_eq, root120_checked_rounded_q032_eq, root120_checked_rounded_q033_eq, root120_checked_rounded_q034_eq, root120_checked_rounded_q035_eq, root120_checked_rounded_q036_eq, root120_checked_rounded_q037_eq, root120_checked_rounded_q038_eq, root120_checked_rounded_q039_eq, root120_checked_rounded_q040_eq, root120_checked_rounded_q041_eq, root120_checked_rounded_q042_eq, root120_checked_rounded_q043_eq, root120_checked_rounded_q044_eq, root120_checked_rounded_q045_eq, root120_checked_rounded_q046_eq, root120_checked_rounded_q047_eq, root120_checked_rounded_q048_eq, root120_checked_rounded_q049_eq, root120_checked_rounded_q050_eq, root120_checked_rounded_q051_eq, root120_checked_rounded_q052_eq, root120_checked_rounded_q053_eq, root120_checked_rounded_q054_eq, root120_checked_rounded_q055_eq, root120_checked_rounded_q056_eq, root120_checked_rounded_q057_eq, root120_checked_rounded_q058_eq, root120_checked_rounded_q059_eq, root120_checked_rounded_q060_eq, root120_checked_rounded_q061_eq, root120_checked_rounded_q062_eq, root120_checked_rounded_q063_eq, root120_checked_rounded_q064_eq, root120_checked_rounded_q065_eq, root120_checked_rounded_q066_eq, root120_checked_rounded_q067_eq, root120_checked_rounded_q068_eq, root120_checked_rounded_q069_eq, root120_checked_rounded_q070_eq, root120_checked_rounded_q071_eq, root120_checked_rounded_q072_eq, root120_checked_rounded_q073_eq, root120_checked_rounded_q074_eq, root120_checked_rounded_q075_eq, root120_checked_rounded_q076_eq, root120_checked_rounded_q077_eq, root120_checked_rounded_q078_eq, root120_checked_rounded_q079_eq, root120_checked_rounded_q080_eq, root120_checked_rounded_q081_eq, root120_checked_rounded_q082_eq, root120_checked_rounded_q083_eq, root120_checked_rounded_q084_eq, root120_checked_rounded_q085_eq, root120_checked_rounded_q086_eq, root120_checked_rounded_q087_eq, root120_checked_rounded_q088_eq, root120_checked_rounded_q089_eq, root120_checked_rounded_q090_eq, root120_checked_rounded_q091_eq, root120_checked_rounded_q092_eq, root120_checked_rounded_q093_eq, root120_checked_rounded_q094_eq, root120_checked_rounded_q095_eq, root120_checked_rounded_q096_eq, root120_checked_rounded_q097_eq, root120_checked_rounded_q098_eq]

theorem rounded_eq : addConstant.round = rounded := by
  rw [← root120_checked_rounded_eq]
  decide +kernel

theorem model_eq : chunkModel 25 = rounded := by
  unfold chunkModel
  rw [split_eq, ce049, linear_eq, constant_eq, addContour_eq, addLinear_eq, addConstant_eq, rounded_eq]


end Li2Lean.P0.CA.Pinned.ModelState25

end
