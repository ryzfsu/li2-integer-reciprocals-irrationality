/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root127TermsEq
public import Li2Lean.P0.CA.Pinned.ModelState23.Assemble.Root121Literal000
public import Li2Lean.P0.CA.Pinned.Root120CheckedGcdLiteral
public import Li2Lean.P0.CA.Pinned.ModelState23.Split384
public import Li2Lean.P0.CA.Pinned.ModelState23.Contour000

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.ModelState23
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

theorem split_eq : chunkSplit 23 = s390 := by
  unfold chunkSplit
  rw [terms_eq]
  exact se390

def linear : Model := ⟨[⟨(-43668272375276554493285623651865123847 / 64000000000000000000000000000000000000 : ℚ), (-5458534046909569311660702956483140473 / 8000000000000000000000000000000000000 : ℚ)⟩, ⟨(-693147180559945309417232121458176569 / 1000000000000000000000000000000000000 : ℚ), (-86643397569993163677154015182272071 / 125000000000000000000000000000000000 : ℚ)⟩], (0 / 1 : ℚ)⟩





private def root120_checked_linear : Model := ⟨[⟨root120_checked_linear_q000, root120_checked_linear_q001⟩, ⟨root120_checked_linear_q002, root120_checked_linear_q003⟩], root120_checked_linear_q004⟩
private theorem root120_checked_linear_eq : root120_checked_linear = linear := by
  simp only [root120_checked_linear, linear, root120_checked_linear_q000_eq, root120_checked_linear_q001_eq, root120_checked_linear_q002_eq, root120_checked_linear_q003_eq, root120_checked_linear_q004_eq]

theorem linear_eq : linModel (chunkX0 23) = linear := by
  rw [← root120_checked_linear_eq]
  decide +kernel

def constant : Model := ⟨[⟨(-2407097923981640051957297729582491741138246507368188755009222175569 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ), (-2407097923981640051957297546935746495790517640345873850888007251443 / 2535301200456458802993406410752000000000000000000000000000000000000 : ℚ)⟩], (0 / 1 : ℚ)⟩



private def root120_checked_constant : Model := ⟨[⟨root120_checked_constant_q000, root120_checked_constant_q001⟩], root120_checked_constant_q002⟩
private theorem root120_checked_constant_eq : root120_checked_constant = constant := by
  simp only [root120_checked_constant, constant, root120_checked_constant_q000_eq, root120_checked_constant_q001_eq, root120_checked_constant_q002_eq]

theorem constant_eq : constModel = constant := by
  rw [← root120_checked_constant_eq]
  decide +kernel

def addContour : Model := ⟨[⟨(-610154474650131354916036521319200968697 / 340282366920938463463374607431768211456 : ℚ), (-152538618658537264246494771711872628719 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-154448558067396474766492414933351554889 / 340282366920938463463374607431768211456 : ℚ), (-154448558057230583716993017146942936415 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-215853853888362863328540468245701261167 / 85070591730234615865843651857942052864 : ℚ), (-863415415553450831480371200812580230033 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(111594154037065315826998823518146198647 / 170141183460469231731687303715884105728 : ℚ), (223188308074131016161783229006174191815 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1078875258877570199957684486043422528805 / 85070591730234615865843651857942052864 : ℚ), (-4315501035510280535550596666956368716259 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1775960795182280638266648252645788336795 / 85070591730234615865843651857942052864 : ℚ), (1775960795182280686185154539398317938677 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-54090622471535824095499882540282798152767 / 340282366920938463463374607431768211456 : ℚ), (-54090622471535823952033381287733278491785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(195044005875974049052785702847077036024033 / 340282366920938463463374607431768211456 : ℚ), (97522002937987024581617108218334169553681 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-295702292189636233478937167517935897587231 / 85070591730234615865843651857942052864 : ℚ), (-591404584379272466913031231106252380172507 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(727148793288496458570451060219514287525093 / 42535295865117307932921825928971026432 : ℚ), (5817190346307971668637290742930186221041499 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-34040133102707833816682347196882866613541357 / 340282366920938463463374607431768211456 : ℚ), (-34040133102707833816621350675703414293714595 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(189866954798210092647188453823495669293113977 / 340282366920938463463374607431768211456 : ℚ), (189866954798210092647239187913833769530550913 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1127376459598344421920801741717281832918065703 / 340282366920938463463374607431768211456 : ℚ), (-563688229799172210960379637469625747163512755 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(6668613793010219056240408636329334324972000197 / 340282366920938463463374607431768211456 : ℚ), (6668613793010219056240444543651686493782132197 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-40508774390712475243276741386418275658804367659 / 340282366920938463463374607431768211456 : ℚ), (-1265899199709764851352397217363497566466393027 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(7739075544194860909107248956294893953634698289 / 10633823966279326983230456482242756608 : ℚ), (123825208707117774545715996211913094016728793097 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1535490735437965046378713565004077050426979460761 / 340282366920938463463374607431768211456 : ℚ), (-767745367718982523189356771541428845582170294477 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9592530881435307843815714988626884336711671137649 / 340282366920938463463374607431768211456 : ℚ), (9592530881435307843815715007256880871207227368897 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15117954099564764443294590989866594602377414653053 / 85070591730234615865843651857942052864 : ℚ), (-15117954099564764443294590985903073554677890633609 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(7291434926358830614121003387826456845672323790205425 / 340282366920938463463374607431768211456 : ℚ), (911429365794853826765125423479992745985319706887071 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(487286337439014387281911712959259 / 340282366920938463463374607431768211456 : ℚ), (487286337450473845298738509852207 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2841848046908568205051881745951 / 5316911983139663491615228241121378304 : ℚ), (45469568752968335330881545295381 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-16594396444179641480222133017919 / 170141183460469231731687303715884105728 : ℚ), (-8297198219994411049320890155321 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-107381388581295408418510007467393 / 340282366920938463463374607431768211456 : ℚ), (-107381388573980093984275889274751 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-86059464962017791497798207002037 / 340282366920938463463374607431768211456 : ℚ), (-86059464955646154163253517190823 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2146202472143474548271874185005 / 21267647932558653966460912964485513216 : ℚ), (-8584809887174280604994081060859 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(4986857256273131035658607039437 / 340282366920938463463374607431768211456 : ℚ), (2493428630602329899228619398465 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9671710295242992762594851166879 / 170141183460469231731687303715884105728 : ℚ), (4835855148705836077589612647567 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(15538509226877063231785244761889 / 340282366920938463463374607431768211456 : ℚ), (15538509230684782065674078828589 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(88592787263988016553924983567 / 5316911983139663491615228241121378304 : ℚ), (1417484597060324489991860415607 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-1773412604324739326958002530473 / 340282366920938463463374607431768211456 : ℚ), (-1773412601383053869134944592013 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1047638776796136140776322764167 / 85070591730234615865843651857942052864 : ℚ), (-4190555104603193574119252906181 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-742658456433301159013890020485 / 85070591730234615865843651857942052864 : ℚ), (-2970633823472186891551023188075 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-664729927636808895237169766867 / 340282366920938463463374607431768211456 : ℚ), (-83091240707710615315586139389 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(200071128664773509940990127613 / 85070591730234615865843651857942052864 : ℚ), (800284516383461000733355534835 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(249647871147374772306516883535 / 85070591730234615865843651857942052864 : ℚ), (499295743044283050269538905025 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(407074915603173436642636486643 / 170141183460469231731687303715884105728 : ℚ), (50884364531396612919169574759 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(302091679561659789220461743549 / 340282366920938463463374607431768211456 : ℚ), (37761460084934440102549285149 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-483531969156849320726248356883 / 170141183460469231731687303715884105728 : ℚ), (-483531968686360310053793752769 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-149417310045113518352699759859 / 85070591730234615865843651857942052864 : ℚ), (-597669239381070817569668901355 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1217707419026877610559616570239 / 340282366920938463463374607431768211456 : ℚ), (608853709845601463470865409353 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-455135661664508669559198225377 / 340282366920938463463374607431768211456 : ℚ), (-455135661127051586858159070755 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1576669540962208284972496778287 / 340282366920938463463374607431768211456 : ℚ), (-788334770249894393305908332157 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(108029848498490425571741920105 / 21267647932558653966460912964485513216 : ℚ), (1728477576298575947085412382843 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(390720531257977804125343090945 / 170141183460469231731687303715884105728 : ℚ), (390720531368141600820903345877 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1581756705216112012338359948951 / 340282366920938463463374607431768211456 : ℚ), (-790878352522432622187010861177 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(40121498143388740805081381035 / 42535295865117307932921825928971026432 : ℚ), (80242996307459388774323048191 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(269328780750909979307605554483 / 340282366920938463463374607431768211456 : ℚ), (67332195193467555121016840765 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (13724926727016501768617349805 / 21267647932558653966460912964485513216 : ℚ)⟩



































































































private def root120_checked_addContour : Model := ⟨[⟨root120_checked_addContour_q000, root120_checked_addContour_q001⟩, ⟨root120_checked_addContour_q002, root120_checked_addContour_q003⟩, ⟨root120_checked_addContour_q004, root120_checked_addContour_q005⟩, ⟨root120_checked_addContour_q006, root120_checked_addContour_q007⟩, ⟨root120_checked_addContour_q008, root120_checked_addContour_q009⟩, ⟨root120_checked_addContour_q010, root120_checked_addContour_q011⟩, ⟨root120_checked_addContour_q012, root120_checked_addContour_q013⟩, ⟨root120_checked_addContour_q014, root120_checked_addContour_q015⟩, ⟨root120_checked_addContour_q016, root120_checked_addContour_q017⟩, ⟨root120_checked_addContour_q018, root120_checked_addContour_q019⟩, ⟨root120_checked_addContour_q020, root120_checked_addContour_q021⟩, ⟨root120_checked_addContour_q022, root120_checked_addContour_q023⟩, ⟨root120_checked_addContour_q024, root120_checked_addContour_q025⟩, ⟨root120_checked_addContour_q026, root120_checked_addContour_q027⟩, ⟨root120_checked_addContour_q028, root120_checked_addContour_q029⟩, ⟨root120_checked_addContour_q030, root120_checked_addContour_q031⟩, ⟨root120_checked_addContour_q032, root120_checked_addContour_q033⟩, ⟨root120_checked_addContour_q034, root120_checked_addContour_q035⟩, ⟨root120_checked_addContour_q036, root120_checked_addContour_q037⟩, ⟨root120_checked_addContour_q038, root120_checked_addContour_q039⟩, ⟨root120_checked_addContour_q040, root120_checked_addContour_q041⟩, ⟨root120_checked_addContour_q042, root120_checked_addContour_q043⟩, ⟨root120_checked_addContour_q044, root120_checked_addContour_q045⟩, ⟨root120_checked_addContour_q046, root120_checked_addContour_q047⟩, ⟨root120_checked_addContour_q048, root120_checked_addContour_q049⟩, ⟨root120_checked_addContour_q050, root120_checked_addContour_q051⟩, ⟨root120_checked_addContour_q052, root120_checked_addContour_q053⟩, ⟨root120_checked_addContour_q054, root120_checked_addContour_q055⟩, ⟨root120_checked_addContour_q056, root120_checked_addContour_q057⟩, ⟨root120_checked_addContour_q058, root120_checked_addContour_q059⟩, ⟨root120_checked_addContour_q060, root120_checked_addContour_q061⟩, ⟨root120_checked_addContour_q062, root120_checked_addContour_q063⟩, ⟨root120_checked_addContour_q064, root120_checked_addContour_q065⟩, ⟨root120_checked_addContour_q066, root120_checked_addContour_q067⟩, ⟨root120_checked_addContour_q068, root120_checked_addContour_q069⟩, ⟨root120_checked_addContour_q070, root120_checked_addContour_q071⟩, ⟨root120_checked_addContour_q072, root120_checked_addContour_q073⟩, ⟨root120_checked_addContour_q074, root120_checked_addContour_q075⟩, ⟨root120_checked_addContour_q076, root120_checked_addContour_q077⟩, ⟨root120_checked_addContour_q078, root120_checked_addContour_q079⟩, ⟨root120_checked_addContour_q080, root120_checked_addContour_q081⟩, ⟨root120_checked_addContour_q082, root120_checked_addContour_q083⟩, ⟨root120_checked_addContour_q084, root120_checked_addContour_q085⟩, ⟨root120_checked_addContour_q086, root120_checked_addContour_q087⟩, ⟨root120_checked_addContour_q088, root120_checked_addContour_q089⟩, ⟨root120_checked_addContour_q090, root120_checked_addContour_q091⟩, ⟨root120_checked_addContour_q092, root120_checked_addContour_q093⟩, ⟨root120_checked_addContour_q094, root120_checked_addContour_q095⟩, ⟨root120_checked_addContour_q096, root120_checked_addContour_q097⟩], root120_checked_addContour_q098⟩
private theorem root120_checked_addContour_eq : root120_checked_addContour = addContour := by
  simp only [root120_checked_addContour, addContour, root120_checked_addContour_q000_eq, root120_checked_addContour_q001_eq, root120_checked_addContour_q002_eq, root120_checked_addContour_q003_eq, root120_checked_addContour_q004_eq, root120_checked_addContour_q005_eq, root120_checked_addContour_q006_eq, root120_checked_addContour_q007_eq, root120_checked_addContour_q008_eq, root120_checked_addContour_q009_eq, root120_checked_addContour_q010_eq, root120_checked_addContour_q011_eq, root120_checked_addContour_q012_eq, root120_checked_addContour_q013_eq, root120_checked_addContour_q014_eq, root120_checked_addContour_q015_eq, root120_checked_addContour_q016_eq, root120_checked_addContour_q017_eq, root120_checked_addContour_q018_eq, root120_checked_addContour_q019_eq, root120_checked_addContour_q020_eq, root120_checked_addContour_q021_eq, root120_checked_addContour_q022_eq, root120_checked_addContour_q023_eq, root120_checked_addContour_q024_eq, root120_checked_addContour_q025_eq, root120_checked_addContour_q026_eq, root120_checked_addContour_q027_eq, root120_checked_addContour_q028_eq, root120_checked_addContour_q029_eq, root120_checked_addContour_q030_eq, root120_checked_addContour_q031_eq, root120_checked_addContour_q032_eq, root120_checked_addContour_q033_eq, root120_checked_addContour_q034_eq, root120_checked_addContour_q035_eq, root120_checked_addContour_q036_eq, root120_checked_addContour_q037_eq, root120_checked_addContour_q038_eq, root120_checked_addContour_q039_eq, root120_checked_addContour_q040_eq, root120_checked_addContour_q041_eq, root120_checked_addContour_q042_eq, root120_checked_addContour_q043_eq, root120_checked_addContour_q044_eq, root120_checked_addContour_q045_eq, root120_checked_addContour_q046_eq, root120_checked_addContour_q047_eq, root120_checked_addContour_q048_eq, root120_checked_addContour_q049_eq, root120_checked_addContour_q050_eq, root120_checked_addContour_q051_eq, root120_checked_addContour_q052_eq, root120_checked_addContour_q053_eq, root120_checked_addContour_q054_eq, root120_checked_addContour_q055_eq, root120_checked_addContour_q056_eq, root120_checked_addContour_q057_eq, root120_checked_addContour_q058_eq, root120_checked_addContour_q059_eq, root120_checked_addContour_q060_eq, root120_checked_addContour_q061_eq, root120_checked_addContour_q062_eq, root120_checked_addContour_q063_eq, root120_checked_addContour_q064_eq, root120_checked_addContour_q065_eq, root120_checked_addContour_q066_eq, root120_checked_addContour_q067_eq, root120_checked_addContour_q068_eq, root120_checked_addContour_q069_eq, root120_checked_addContour_q070_eq, root120_checked_addContour_q071_eq, root120_checked_addContour_q072_eq, root120_checked_addContour_q073_eq, root120_checked_addContour_q074_eq, root120_checked_addContour_q075_eq, root120_checked_addContour_q076_eq, root120_checked_addContour_q077_eq, root120_checked_addContour_q078_eq, root120_checked_addContour_q079_eq, root120_checked_addContour_q080_eq, root120_checked_addContour_q081_eq, root120_checked_addContour_q082_eq, root120_checked_addContour_q083_eq, root120_checked_addContour_q084_eq, root120_checked_addContour_q085_eq, root120_checked_addContour_q086_eq, root120_checked_addContour_q087_eq, root120_checked_addContour_q088_eq, root120_checked_addContour_q089_eq, root120_checked_addContour_q090_eq, root120_checked_addContour_q091_eq, root120_checked_addContour_q092_eq, root120_checked_addContour_q093_eq, root120_checked_addContour_q094_eq, root120_checked_addContour_q095_eq, root120_checked_addContour_q096_eq, root120_checked_addContour_q097_eq, root120_checked_addContour_q098_eq]

theorem addContour_eq : s390.model.add c049.1 = addContour := by
  rw [← root120_checked_addContour_eq]
  decide +kernel

def addLinear : Model := ⟨[⟨(-12257585117553331712160074484602454170631112221219561394203376233 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ), (-3064396279330189666881843922532262096615251487623405900395749119 / 1237940039285380274899124224000000000000000000000000000000000000 : ℚ)⟩, ⟨(-5679820915871965828474444536514144268626765033494842767613195449 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ), (-5679820915724032643701315972591654583645320198633251782762792303 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ)⟩, ⟨(-215853853888362863328540468245701261167 / 85070591730234615865843651857942052864 : ℚ), (-863415415553450831480371200812580230033 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(111594154037065315826998823518146198647 / 170141183460469231731687303715884105728 : ℚ), (223188308074131016161783229006174191815 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1078875258877570199957684486043422528805 / 85070591730234615865843651857942052864 : ℚ), (-4315501035510280535550596666956368716259 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1775960795182280638266648252645788336795 / 85070591730234615865843651857942052864 : ℚ), (1775960795182280686185154539398317938677 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-54090622471535824095499882540282798152767 / 340282366920938463463374607431768211456 : ℚ), (-54090622471535823952033381287733278491785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(195044005875974049052785702847077036024033 / 340282366920938463463374607431768211456 : ℚ), (97522002937987024581617108218334169553681 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-295702292189636233478937167517935897587231 / 85070591730234615865843651857942052864 : ℚ), (-591404584379272466913031231106252380172507 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(727148793288496458570451060219514287525093 / 42535295865117307932921825928971026432 : ℚ), (5817190346307971668637290742930186221041499 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-34040133102707833816682347196882866613541357 / 340282366920938463463374607431768211456 : ℚ), (-34040133102707833816621350675703414293714595 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(189866954798210092647188453823495669293113977 / 340282366920938463463374607431768211456 : ℚ), (189866954798210092647239187913833769530550913 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1127376459598344421920801741717281832918065703 / 340282366920938463463374607431768211456 : ℚ), (-563688229799172210960379637469625747163512755 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(6668613793010219056240408636329334324972000197 / 340282366920938463463374607431768211456 : ℚ), (6668613793010219056240444543651686493782132197 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-40508774390712475243276741386418275658804367659 / 340282366920938463463374607431768211456 : ℚ), (-1265899199709764851352397217363497566466393027 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(7739075544194860909107248956294893953634698289 / 10633823966279326983230456482242756608 : ℚ), (123825208707117774545715996211913094016728793097 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1535490735437965046378713565004077050426979460761 / 340282366920938463463374607431768211456 : ℚ), (-767745367718982523189356771541428845582170294477 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9592530881435307843815714988626884336711671137649 / 340282366920938463463374607431768211456 : ℚ), (9592530881435307843815715007256880871207227368897 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15117954099564764443294590989866594602377414653053 / 85070591730234615865843651857942052864 : ℚ), (-15117954099564764443294590985903073554677890633609 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(7291434926358830614121003387826456845672323790205425 / 340282366920938463463374607431768211456 : ℚ), (911429365794853826765125423479992745985319706887071 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(487286337439014387281911712959259 / 340282366920938463463374607431768211456 : ℚ), (487286337450473845298738509852207 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2841848046908568205051881745951 / 5316911983139663491615228241121378304 : ℚ), (45469568752968335330881545295381 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-16594396444179641480222133017919 / 170141183460469231731687303715884105728 : ℚ), (-8297198219994411049320890155321 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-107381388581295408418510007467393 / 340282366920938463463374607431768211456 : ℚ), (-107381388573980093984275889274751 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-86059464962017791497798207002037 / 340282366920938463463374607431768211456 : ℚ), (-86059464955646154163253517190823 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2146202472143474548271874185005 / 21267647932558653966460912964485513216 : ℚ), (-8584809887174280604994081060859 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(4986857256273131035658607039437 / 340282366920938463463374607431768211456 : ℚ), (2493428630602329899228619398465 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9671710295242992762594851166879 / 170141183460469231731687303715884105728 : ℚ), (4835855148705836077589612647567 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(15538509226877063231785244761889 / 340282366920938463463374607431768211456 : ℚ), (15538509230684782065674078828589 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(88592787263988016553924983567 / 5316911983139663491615228241121378304 : ℚ), (1417484597060324489991860415607 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-1773412604324739326958002530473 / 340282366920938463463374607431768211456 : ℚ), (-1773412601383053869134944592013 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1047638776796136140776322764167 / 85070591730234615865843651857942052864 : ℚ), (-4190555104603193574119252906181 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-742658456433301159013890020485 / 85070591730234615865843651857942052864 : ℚ), (-2970633823472186891551023188075 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-664729927636808895237169766867 / 340282366920938463463374607431768211456 : ℚ), (-83091240707710615315586139389 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(200071128664773509940990127613 / 85070591730234615865843651857942052864 : ℚ), (800284516383461000733355534835 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(249647871147374772306516883535 / 85070591730234615865843651857942052864 : ℚ), (499295743044283050269538905025 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(407074915603173436642636486643 / 170141183460469231731687303715884105728 : ℚ), (50884364531396612919169574759 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(302091679561659789220461743549 / 340282366920938463463374607431768211456 : ℚ), (37761460084934440102549285149 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-483531969156849320726248356883 / 170141183460469231731687303715884105728 : ℚ), (-483531968686360310053793752769 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-149417310045113518352699759859 / 85070591730234615865843651857942052864 : ℚ), (-597669239381070817569668901355 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1217707419026877610559616570239 / 340282366920938463463374607431768211456 : ℚ), (608853709845601463470865409353 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-455135661664508669559198225377 / 340282366920938463463374607431768211456 : ℚ), (-455135661127051586858159070755 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1576669540962208284972496778287 / 340282366920938463463374607431768211456 : ℚ), (-788334770249894393305908332157 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(108029848498490425571741920105 / 21267647932558653966460912964485513216 : ℚ), (1728477576298575947085412382843 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(390720531257977804125343090945 / 170141183460469231731687303715884105728 : ℚ), (390720531368141600820903345877 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1581756705216112012338359948951 / 340282366920938463463374607431768211456 : ℚ), (-790878352522432622187010861177 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(40121498143388740805081381035 / 42535295865117307932921825928971026432 : ℚ), (80242996307459388774323048191 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(269328780750909979307605554483 / 340282366920938463463374607431768211456 : ℚ), (67332195193467555121016840765 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (13724926727016501768617349805 / 21267647932558653966460912964485513216 : ℚ)⟩



































































































private def root120_checked_addLinear : Model := ⟨[⟨root120_checked_addLinear_q000, root120_checked_addLinear_q001⟩, ⟨root120_checked_addLinear_q002, root120_checked_addLinear_q003⟩, ⟨root120_checked_addLinear_q004, root120_checked_addLinear_q005⟩, ⟨root120_checked_addLinear_q006, root120_checked_addLinear_q007⟩, ⟨root120_checked_addLinear_q008, root120_checked_addLinear_q009⟩, ⟨root120_checked_addLinear_q010, root120_checked_addLinear_q011⟩, ⟨root120_checked_addLinear_q012, root120_checked_addLinear_q013⟩, ⟨root120_checked_addLinear_q014, root120_checked_addLinear_q015⟩, ⟨root120_checked_addLinear_q016, root120_checked_addLinear_q017⟩, ⟨root120_checked_addLinear_q018, root120_checked_addLinear_q019⟩, ⟨root120_checked_addLinear_q020, root120_checked_addLinear_q021⟩, ⟨root120_checked_addLinear_q022, root120_checked_addLinear_q023⟩, ⟨root120_checked_addLinear_q024, root120_checked_addLinear_q025⟩, ⟨root120_checked_addLinear_q026, root120_checked_addLinear_q027⟩, ⟨root120_checked_addLinear_q028, root120_checked_addLinear_q029⟩, ⟨root120_checked_addLinear_q030, root120_checked_addLinear_q031⟩, ⟨root120_checked_addLinear_q032, root120_checked_addLinear_q033⟩, ⟨root120_checked_addLinear_q034, root120_checked_addLinear_q035⟩, ⟨root120_checked_addLinear_q036, root120_checked_addLinear_q037⟩, ⟨root120_checked_addLinear_q038, root120_checked_addLinear_q039⟩, ⟨root120_checked_addLinear_q040, root120_checked_addLinear_q041⟩, ⟨root120_checked_addLinear_q042, root120_checked_addLinear_q043⟩, ⟨root120_checked_addLinear_q044, root120_checked_addLinear_q045⟩, ⟨root120_checked_addLinear_q046, root120_checked_addLinear_q047⟩, ⟨root120_checked_addLinear_q048, root120_checked_addLinear_q049⟩, ⟨root120_checked_addLinear_q050, root120_checked_addLinear_q051⟩, ⟨root120_checked_addLinear_q052, root120_checked_addLinear_q053⟩, ⟨root120_checked_addLinear_q054, root120_checked_addLinear_q055⟩, ⟨root120_checked_addLinear_q056, root120_checked_addLinear_q057⟩, ⟨root120_checked_addLinear_q058, root120_checked_addLinear_q059⟩, ⟨root120_checked_addLinear_q060, root120_checked_addLinear_q061⟩, ⟨root120_checked_addLinear_q062, root120_checked_addLinear_q063⟩, ⟨root120_checked_addLinear_q064, root120_checked_addLinear_q065⟩, ⟨root120_checked_addLinear_q066, root120_checked_addLinear_q067⟩, ⟨root120_checked_addLinear_q068, root120_checked_addLinear_q069⟩, ⟨root120_checked_addLinear_q070, root120_checked_addLinear_q071⟩, ⟨root120_checked_addLinear_q072, root120_checked_addLinear_q073⟩, ⟨root120_checked_addLinear_q074, root120_checked_addLinear_q075⟩, ⟨root120_checked_addLinear_q076, root120_checked_addLinear_q077⟩, ⟨root120_checked_addLinear_q078, root120_checked_addLinear_q079⟩, ⟨root120_checked_addLinear_q080, root120_checked_addLinear_q081⟩, ⟨root120_checked_addLinear_q082, root120_checked_addLinear_q083⟩, ⟨root120_checked_addLinear_q084, root120_checked_addLinear_q085⟩, ⟨root120_checked_addLinear_q086, root120_checked_addLinear_q087⟩, ⟨root120_checked_addLinear_q088, root120_checked_addLinear_q089⟩, ⟨root120_checked_addLinear_q090, root120_checked_addLinear_q091⟩, ⟨root120_checked_addLinear_q092, root120_checked_addLinear_q093⟩, ⟨root120_checked_addLinear_q094, root120_checked_addLinear_q095⟩, ⟨root120_checked_addLinear_q096, root120_checked_addLinear_q097⟩], root120_checked_addLinear_q098⟩
private theorem root120_checked_addLinear_eq : root120_checked_addLinear = addLinear := by
  simp only [root120_checked_addLinear, addLinear, root120_checked_addLinear_q000_eq, root120_checked_addLinear_q001_eq, root120_checked_addLinear_q002_eq, root120_checked_addLinear_q003_eq, root120_checked_addLinear_q004_eq, root120_checked_addLinear_q005_eq, root120_checked_addLinear_q006_eq, root120_checked_addLinear_q007_eq, root120_checked_addLinear_q008_eq, root120_checked_addLinear_q009_eq, root120_checked_addLinear_q010_eq, root120_checked_addLinear_q011_eq, root120_checked_addLinear_q012_eq, root120_checked_addLinear_q013_eq, root120_checked_addLinear_q014_eq, root120_checked_addLinear_q015_eq, root120_checked_addLinear_q016_eq, root120_checked_addLinear_q017_eq, root120_checked_addLinear_q018_eq, root120_checked_addLinear_q019_eq, root120_checked_addLinear_q020_eq, root120_checked_addLinear_q021_eq, root120_checked_addLinear_q022_eq, root120_checked_addLinear_q023_eq, root120_checked_addLinear_q024_eq, root120_checked_addLinear_q025_eq, root120_checked_addLinear_q026_eq, root120_checked_addLinear_q027_eq, root120_checked_addLinear_q028_eq, root120_checked_addLinear_q029_eq, root120_checked_addLinear_q030_eq, root120_checked_addLinear_q031_eq, root120_checked_addLinear_q032_eq, root120_checked_addLinear_q033_eq, root120_checked_addLinear_q034_eq, root120_checked_addLinear_q035_eq, root120_checked_addLinear_q036_eq, root120_checked_addLinear_q037_eq, root120_checked_addLinear_q038_eq, root120_checked_addLinear_q039_eq, root120_checked_addLinear_q040_eq, root120_checked_addLinear_q041_eq, root120_checked_addLinear_q042_eq, root120_checked_addLinear_q043_eq, root120_checked_addLinear_q044_eq, root120_checked_addLinear_q045_eq, root120_checked_addLinear_q046_eq, root120_checked_addLinear_q047_eq, root120_checked_addLinear_q048_eq, root120_checked_addLinear_q049_eq, root120_checked_addLinear_q050_eq, root120_checked_addLinear_q051_eq, root120_checked_addLinear_q052_eq, root120_checked_addLinear_q053_eq, root120_checked_addLinear_q054_eq, root120_checked_addLinear_q055_eq, root120_checked_addLinear_q056_eq, root120_checked_addLinear_q057_eq, root120_checked_addLinear_q058_eq, root120_checked_addLinear_q059_eq, root120_checked_addLinear_q060_eq, root120_checked_addLinear_q061_eq, root120_checked_addLinear_q062_eq, root120_checked_addLinear_q063_eq, root120_checked_addLinear_q064_eq, root120_checked_addLinear_q065_eq, root120_checked_addLinear_q066_eq, root120_checked_addLinear_q067_eq, root120_checked_addLinear_q068_eq, root120_checked_addLinear_q069_eq, root120_checked_addLinear_q070_eq, root120_checked_addLinear_q071_eq, root120_checked_addLinear_q072_eq, root120_checked_addLinear_q073_eq, root120_checked_addLinear_q074_eq, root120_checked_addLinear_q075_eq, root120_checked_addLinear_q076_eq, root120_checked_addLinear_q077_eq, root120_checked_addLinear_q078_eq, root120_checked_addLinear_q079_eq, root120_checked_addLinear_q080_eq, root120_checked_addLinear_q081_eq, root120_checked_addLinear_q082_eq, root120_checked_addLinear_q083_eq, root120_checked_addLinear_q084_eq, root120_checked_addLinear_q085_eq, root120_checked_addLinear_q086_eq, root120_checked_addLinear_q087_eq, root120_checked_addLinear_q088_eq, root120_checked_addLinear_q089_eq, root120_checked_addLinear_q090_eq, root120_checked_addLinear_q091_eq, root120_checked_addLinear_q092_eq, root120_checked_addLinear_q093_eq, root120_checked_addLinear_q094_eq, root120_checked_addLinear_q095_eq, root120_checked_addLinear_q096_eq, root120_checked_addLinear_q097_eq, root120_checked_addLinear_q098_eq]

theorem addLinear_eq : addContour.add linear = addLinear := by
  rw [← root120_checked_addLinear_eq]
  decide +kernel

def addConstant : Model := ⟨[⟨(-1736596300833789177716651173139789655300275192926520837768270161373 / 507060240091291760598681282150400000000000000000000000000000000000 : ℚ), (-1736596300809973697946262780056363853931710537399721826979700289431 / 507060240091291760598681282150400000000000000000000000000000000000 : ℚ)⟩, ⟨(-5679820915871965828474444536514144268626765033494842767613195449 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ), (-5679820915724032643701315972591654583645320198633251782762792303 / 4951760157141521099596496896000000000000000000000000000000000000 : ℚ)⟩, ⟨(-215853853888362863328540468245701261167 / 85070591730234615865843651857942052864 : ℚ), (-863415415553450831480371200812580230033 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(111594154037065315826998823518146198647 / 170141183460469231731687303715884105728 : ℚ), (223188308074131016161783229006174191815 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1078875258877570199957684486043422528805 / 85070591730234615865843651857942052864 : ℚ), (-4315501035510280535550596666956368716259 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1775960795182280638266648252645788336795 / 85070591730234615865843651857942052864 : ℚ), (1775960795182280686185154539398317938677 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-54090622471535824095499882540282798152767 / 340282366920938463463374607431768211456 : ℚ), (-54090622471535823952033381287733278491785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(195044005875974049052785702847077036024033 / 340282366920938463463374607431768211456 : ℚ), (97522002937987024581617108218334169553681 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-295702292189636233478937167517935897587231 / 85070591730234615865843651857942052864 : ℚ), (-591404584379272466913031231106252380172507 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(727148793288496458570451060219514287525093 / 42535295865117307932921825928971026432 : ℚ), (5817190346307971668637290742930186221041499 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-34040133102707833816682347196882866613541357 / 340282366920938463463374607431768211456 : ℚ), (-34040133102707833816621350675703414293714595 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(189866954798210092647188453823495669293113977 / 340282366920938463463374607431768211456 : ℚ), (189866954798210092647239187913833769530550913 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1127376459598344421920801741717281832918065703 / 340282366920938463463374607431768211456 : ℚ), (-563688229799172210960379637469625747163512755 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(6668613793010219056240408636329334324972000197 / 340282366920938463463374607431768211456 : ℚ), (6668613793010219056240444543651686493782132197 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-40508774390712475243276741386418275658804367659 / 340282366920938463463374607431768211456 : ℚ), (-1265899199709764851352397217363497566466393027 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(7739075544194860909107248956294893953634698289 / 10633823966279326983230456482242756608 : ℚ), (123825208707117774545715996211913094016728793097 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1535490735437965046378713565004077050426979460761 / 340282366920938463463374607431768211456 : ℚ), (-767745367718982523189356771541428845582170294477 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9592530881435307843815714988626884336711671137649 / 340282366920938463463374607431768211456 : ℚ), (9592530881435307843815715007256880871207227368897 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15117954099564764443294590989866594602377414653053 / 85070591730234615865843651857942052864 : ℚ), (-15117954099564764443294590985903073554677890633609 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(7291434926358830614121003387826456845672323790205425 / 340282366920938463463374607431768211456 : ℚ), (911429365794853826765125423479992745985319706887071 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(487286337439014387281911712959259 / 340282366920938463463374607431768211456 : ℚ), (487286337450473845298738509852207 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2841848046908568205051881745951 / 5316911983139663491615228241121378304 : ℚ), (45469568752968335330881545295381 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-16594396444179641480222133017919 / 170141183460469231731687303715884105728 : ℚ), (-8297198219994411049320890155321 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-107381388581295408418510007467393 / 340282366920938463463374607431768211456 : ℚ), (-107381388573980093984275889274751 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-86059464962017791497798207002037 / 340282366920938463463374607431768211456 : ℚ), (-86059464955646154163253517190823 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2146202472143474548271874185005 / 21267647932558653966460912964485513216 : ℚ), (-8584809887174280604994081060859 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(4986857256273131035658607039437 / 340282366920938463463374607431768211456 : ℚ), (2493428630602329899228619398465 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9671710295242992762594851166879 / 170141183460469231731687303715884105728 : ℚ), (4835855148705836077589612647567 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(15538509226877063231785244761889 / 340282366920938463463374607431768211456 : ℚ), (15538509230684782065674078828589 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(88592787263988016553924983567 / 5316911983139663491615228241121378304 : ℚ), (1417484597060324489991860415607 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-1773412604324739326958002530473 / 340282366920938463463374607431768211456 : ℚ), (-1773412601383053869134944592013 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1047638776796136140776322764167 / 85070591730234615865843651857942052864 : ℚ), (-4190555104603193574119252906181 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-742658456433301159013890020485 / 85070591730234615865843651857942052864 : ℚ), (-2970633823472186891551023188075 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-664729927636808895237169766867 / 340282366920938463463374607431768211456 : ℚ), (-83091240707710615315586139389 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(200071128664773509940990127613 / 85070591730234615865843651857942052864 : ℚ), (800284516383461000733355534835 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(249647871147374772306516883535 / 85070591730234615865843651857942052864 : ℚ), (499295743044283050269538905025 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(407074915603173436642636486643 / 170141183460469231731687303715884105728 : ℚ), (50884364531396612919169574759 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(302091679561659789220461743549 / 340282366920938463463374607431768211456 : ℚ), (37761460084934440102549285149 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-483531969156849320726248356883 / 170141183460469231731687303715884105728 : ℚ), (-483531968686360310053793752769 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-149417310045113518352699759859 / 85070591730234615865843651857942052864 : ℚ), (-597669239381070817569668901355 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1217707419026877610559616570239 / 340282366920938463463374607431768211456 : ℚ), (608853709845601463470865409353 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-455135661664508669559198225377 / 340282366920938463463374607431768211456 : ℚ), (-455135661127051586858159070755 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1576669540962208284972496778287 / 340282366920938463463374607431768211456 : ℚ), (-788334770249894393305908332157 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(108029848498490425571741920105 / 21267647932558653966460912964485513216 : ℚ), (1728477576298575947085412382843 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(390720531257977804125343090945 / 170141183460469231731687303715884105728 : ℚ), (390720531368141600820903345877 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1581756705216112012338359948951 / 340282366920938463463374607431768211456 : ℚ), (-790878352522432622187010861177 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(40121498143388740805081381035 / 42535295865117307932921825928971026432 : ℚ), (80242996307459388774323048191 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(269328780750909979307605554483 / 340282366920938463463374607431768211456 : ℚ), (67332195193467555121016840765 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (13724926727016501768617349805 / 21267647932558653966460912964485513216 : ℚ)⟩



































































































private def root120_checked_addConstant : Model := ⟨[⟨root120_checked_addConstant_q000, root120_checked_addConstant_q001⟩, ⟨root120_checked_addConstant_q002, root120_checked_addConstant_q003⟩, ⟨root120_checked_addConstant_q004, root120_checked_addConstant_q005⟩, ⟨root120_checked_addConstant_q006, root120_checked_addConstant_q007⟩, ⟨root120_checked_addConstant_q008, root120_checked_addConstant_q009⟩, ⟨root120_checked_addConstant_q010, root120_checked_addConstant_q011⟩, ⟨root120_checked_addConstant_q012, root120_checked_addConstant_q013⟩, ⟨root120_checked_addConstant_q014, root120_checked_addConstant_q015⟩, ⟨root120_checked_addConstant_q016, root120_checked_addConstant_q017⟩, ⟨root120_checked_addConstant_q018, root120_checked_addConstant_q019⟩, ⟨root120_checked_addConstant_q020, root120_checked_addConstant_q021⟩, ⟨root120_checked_addConstant_q022, root120_checked_addConstant_q023⟩, ⟨root120_checked_addConstant_q024, root120_checked_addConstant_q025⟩, ⟨root120_checked_addConstant_q026, root120_checked_addConstant_q027⟩, ⟨root120_checked_addConstant_q028, root120_checked_addConstant_q029⟩, ⟨root120_checked_addConstant_q030, root120_checked_addConstant_q031⟩, ⟨root120_checked_addConstant_q032, root120_checked_addConstant_q033⟩, ⟨root120_checked_addConstant_q034, root120_checked_addConstant_q035⟩, ⟨root120_checked_addConstant_q036, root120_checked_addConstant_q037⟩, ⟨root120_checked_addConstant_q038, root120_checked_addConstant_q039⟩, ⟨root120_checked_addConstant_q040, root120_checked_addConstant_q041⟩, ⟨root120_checked_addConstant_q042, root120_checked_addConstant_q043⟩, ⟨root120_checked_addConstant_q044, root120_checked_addConstant_q045⟩, ⟨root120_checked_addConstant_q046, root120_checked_addConstant_q047⟩, ⟨root120_checked_addConstant_q048, root120_checked_addConstant_q049⟩, ⟨root120_checked_addConstant_q050, root120_checked_addConstant_q051⟩, ⟨root120_checked_addConstant_q052, root120_checked_addConstant_q053⟩, ⟨root120_checked_addConstant_q054, root120_checked_addConstant_q055⟩, ⟨root120_checked_addConstant_q056, root120_checked_addConstant_q057⟩, ⟨root120_checked_addConstant_q058, root120_checked_addConstant_q059⟩, ⟨root120_checked_addConstant_q060, root120_checked_addConstant_q061⟩, ⟨root120_checked_addConstant_q062, root120_checked_addConstant_q063⟩, ⟨root120_checked_addConstant_q064, root120_checked_addConstant_q065⟩, ⟨root120_checked_addConstant_q066, root120_checked_addConstant_q067⟩, ⟨root120_checked_addConstant_q068, root120_checked_addConstant_q069⟩, ⟨root120_checked_addConstant_q070, root120_checked_addConstant_q071⟩, ⟨root120_checked_addConstant_q072, root120_checked_addConstant_q073⟩, ⟨root120_checked_addConstant_q074, root120_checked_addConstant_q075⟩, ⟨root120_checked_addConstant_q076, root120_checked_addConstant_q077⟩, ⟨root120_checked_addConstant_q078, root120_checked_addConstant_q079⟩, ⟨root120_checked_addConstant_q080, root120_checked_addConstant_q081⟩, ⟨root120_checked_addConstant_q082, root120_checked_addConstant_q083⟩, ⟨root120_checked_addConstant_q084, root120_checked_addConstant_q085⟩, ⟨root120_checked_addConstant_q086, root120_checked_addConstant_q087⟩, ⟨root120_checked_addConstant_q088, root120_checked_addConstant_q089⟩, ⟨root120_checked_addConstant_q090, root120_checked_addConstant_q091⟩, ⟨root120_checked_addConstant_q092, root120_checked_addConstant_q093⟩, ⟨root120_checked_addConstant_q094, root120_checked_addConstant_q095⟩, ⟨root120_checked_addConstant_q096, root120_checked_addConstant_q097⟩], root120_checked_addConstant_q098⟩
private theorem root120_checked_addConstant_eq : root120_checked_addConstant = addConstant := by
  simp only [root120_checked_addConstant, addConstant, root120_checked_addConstant_q000_eq, root120_checked_addConstant_q001_eq, root120_checked_addConstant_q002_eq, root120_checked_addConstant_q003_eq, root120_checked_addConstant_q004_eq, root120_checked_addConstant_q005_eq, root120_checked_addConstant_q006_eq, root120_checked_addConstant_q007_eq, root120_checked_addConstant_q008_eq, root120_checked_addConstant_q009_eq, root120_checked_addConstant_q010_eq, root120_checked_addConstant_q011_eq, root120_checked_addConstant_q012_eq, root120_checked_addConstant_q013_eq, root120_checked_addConstant_q014_eq, root120_checked_addConstant_q015_eq, root120_checked_addConstant_q016_eq, root120_checked_addConstant_q017_eq, root120_checked_addConstant_q018_eq, root120_checked_addConstant_q019_eq, root120_checked_addConstant_q020_eq, root120_checked_addConstant_q021_eq, root120_checked_addConstant_q022_eq, root120_checked_addConstant_q023_eq, root120_checked_addConstant_q024_eq, root120_checked_addConstant_q025_eq, root120_checked_addConstant_q026_eq, root120_checked_addConstant_q027_eq, root120_checked_addConstant_q028_eq, root120_checked_addConstant_q029_eq, root120_checked_addConstant_q030_eq, root120_checked_addConstant_q031_eq, root120_checked_addConstant_q032_eq, root120_checked_addConstant_q033_eq, root120_checked_addConstant_q034_eq, root120_checked_addConstant_q035_eq, root120_checked_addConstant_q036_eq, root120_checked_addConstant_q037_eq, root120_checked_addConstant_q038_eq, root120_checked_addConstant_q039_eq, root120_checked_addConstant_q040_eq, root120_checked_addConstant_q041_eq, root120_checked_addConstant_q042_eq, root120_checked_addConstant_q043_eq, root120_checked_addConstant_q044_eq, root120_checked_addConstant_q045_eq, root120_checked_addConstant_q046_eq, root120_checked_addConstant_q047_eq, root120_checked_addConstant_q048_eq, root120_checked_addConstant_q049_eq, root120_checked_addConstant_q050_eq, root120_checked_addConstant_q051_eq, root120_checked_addConstant_q052_eq, root120_checked_addConstant_q053_eq, root120_checked_addConstant_q054_eq, root120_checked_addConstant_q055_eq, root120_checked_addConstant_q056_eq, root120_checked_addConstant_q057_eq, root120_checked_addConstant_q058_eq, root120_checked_addConstant_q059_eq, root120_checked_addConstant_q060_eq, root120_checked_addConstant_q061_eq, root120_checked_addConstant_q062_eq, root120_checked_addConstant_q063_eq, root120_checked_addConstant_q064_eq, root120_checked_addConstant_q065_eq, root120_checked_addConstant_q066_eq, root120_checked_addConstant_q067_eq, root120_checked_addConstant_q068_eq, root120_checked_addConstant_q069_eq, root120_checked_addConstant_q070_eq, root120_checked_addConstant_q071_eq, root120_checked_addConstant_q072_eq, root120_checked_addConstant_q073_eq, root120_checked_addConstant_q074_eq, root120_checked_addConstant_q075_eq, root120_checked_addConstant_q076_eq, root120_checked_addConstant_q077_eq, root120_checked_addConstant_q078_eq, root120_checked_addConstant_q079_eq, root120_checked_addConstant_q080_eq, root120_checked_addConstant_q081_eq, root120_checked_addConstant_q082_eq, root120_checked_addConstant_q083_eq, root120_checked_addConstant_q084_eq, root120_checked_addConstant_q085_eq, root120_checked_addConstant_q086_eq, root120_checked_addConstant_q087_eq, root120_checked_addConstant_q088_eq, root120_checked_addConstant_q089_eq, root120_checked_addConstant_q090_eq, root120_checked_addConstant_q091_eq, root120_checked_addConstant_q092_eq, root120_checked_addConstant_q093_eq, root120_checked_addConstant_q094_eq, root120_checked_addConstant_q095_eq, root120_checked_addConstant_q096_eq, root120_checked_addConstant_q097_eq, root120_checked_addConstant_q098_eq]

theorem addConstant_eq : addLinear.add constant = addConstant := by
  rw [← root120_checked_addConstant_eq]
  decide +kernel

def rounded : Model := ⟨[⟨(-582705024877789222660292870568392984831 / 170141183460469231731687303715884105728 : ℚ), (-18209532027181189802977004408603817845 / 5316911983139663491615228241121378304 : ℚ)⟩, ⟨(-390314321292909768904436557697506039603 / 340282366920938463463374607431768211456 : ℚ), (-97578580320685969463734289977774355197 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-215853853888362863328540468245701261167 / 85070591730234615865843651857942052864 : ℚ), (-863415415553450831480371200812580230033 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(111594154037065315826998823518146198647 / 170141183460469231731687303715884105728 : ℚ), (223188308074131016161783229006174191815 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1078875258877570199957684486043422528805 / 85070591730234615865843651857942052864 : ℚ), (-4315501035510280535550596666956368716259 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1775960795182280638266648252645788336795 / 85070591730234615865843651857942052864 : ℚ), (1775960795182280686185154539398317938677 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-54090622471535824095499882540282798152767 / 340282366920938463463374607431768211456 : ℚ), (-54090622471535823952033381287733278491785 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(195044005875974049052785702847077036024033 / 340282366920938463463374607431768211456 : ℚ), (97522002937987024581617108218334169553681 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-295702292189636233478937167517935897587231 / 85070591730234615865843651857942052864 : ℚ), (-591404584379272466913031231106252380172507 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(727148793288496458570451060219514287525093 / 42535295865117307932921825928971026432 : ℚ), (5817190346307971668637290742930186221041499 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-34040133102707833816682347196882866613541357 / 340282366920938463463374607431768211456 : ℚ), (-34040133102707833816621350675703414293714595 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(189866954798210092647188453823495669293113977 / 340282366920938463463374607431768211456 : ℚ), (189866954798210092647239187913833769530550913 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1127376459598344421920801741717281832918065703 / 340282366920938463463374607431768211456 : ℚ), (-563688229799172210960379637469625747163512755 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(6668613793010219056240408636329334324972000197 / 340282366920938463463374607431768211456 : ℚ), (6668613793010219056240444543651686493782132197 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-40508774390712475243276741386418275658804367659 / 340282366920938463463374607431768211456 : ℚ), (-1265899199709764851352397217363497566466393027 / 10633823966279326983230456482242756608 : ℚ)⟩, ⟨(7739075544194860909107248956294893953634698289 / 10633823966279326983230456482242756608 : ℚ), (123825208707117774545715996211913094016728793097 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1535490735437965046378713565004077050426979460761 / 340282366920938463463374607431768211456 : ℚ), (-767745367718982523189356771541428845582170294477 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9592530881435307843815714988626884336711671137649 / 340282366920938463463374607431768211456 : ℚ), (9592530881435307843815715007256880871207227368897 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-15117954099564764443294590989866594602377414653053 / 85070591730234615865843651857942052864 : ℚ), (-15117954099564764443294590985903073554677890633609 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(7291434926358830614121003387826456845672323790205425 / 340282366920938463463374607431768211456 : ℚ), (911429365794853826765125423479992745985319706887071 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(487286337439014387281911712959259 / 340282366920938463463374607431768211456 : ℚ), (487286337450473845298738509852207 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(2841848046908568205051881745951 / 5316911983139663491615228241121378304 : ℚ), (45469568752968335330881545295381 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-16594396444179641480222133017919 / 170141183460469231731687303715884105728 : ℚ), (-8297198219994411049320890155321 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-107381388581295408418510007467393 / 340282366920938463463374607431768211456 : ℚ), (-107381388573980093984275889274751 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-86059464962017791497798207002037 / 340282366920938463463374607431768211456 : ℚ), (-86059464955646154163253517190823 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-2146202472143474548271874185005 / 21267647932558653966460912964485513216 : ℚ), (-8584809887174280604994081060859 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(4986857256273131035658607039437 / 340282366920938463463374607431768211456 : ℚ), (2493428630602329899228619398465 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(9671710295242992762594851166879 / 170141183460469231731687303715884105728 : ℚ), (4835855148705836077589612647567 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(15538509226877063231785244761889 / 340282366920938463463374607431768211456 : ℚ), (15538509230684782065674078828589 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(88592787263988016553924983567 / 5316911983139663491615228241121378304 : ℚ), (1417484597060324489991860415607 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-1773412604324739326958002530473 / 340282366920938463463374607431768211456 : ℚ), (-1773412601383053869134944592013 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1047638776796136140776322764167 / 85070591730234615865843651857942052864 : ℚ), (-4190555104603193574119252906181 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-742658456433301159013890020485 / 85070591730234615865843651857942052864 : ℚ), (-2970633823472186891551023188075 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-664729927636808895237169766867 / 340282366920938463463374607431768211456 : ℚ), (-83091240707710615315586139389 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(200071128664773509940990127613 / 85070591730234615865843651857942052864 : ℚ), (800284516383461000733355534835 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(249647871147374772306516883535 / 85070591730234615865843651857942052864 : ℚ), (499295743044283050269538905025 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(407074915603173436642636486643 / 170141183460469231731687303715884105728 : ℚ), (50884364531396612919169574759 / 21267647932558653966460912964485513216 : ℚ)⟩, ⟨(302091679561659789220461743549 / 340282366920938463463374607431768211456 : ℚ), (37761460084934440102549285149 / 42535295865117307932921825928971026432 : ℚ)⟩, ⟨(-483531969156849320726248356883 / 170141183460469231731687303715884105728 : ℚ), (-483531968686360310053793752769 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-149417310045113518352699759859 / 85070591730234615865843651857942052864 : ℚ), (-597669239381070817569668901355 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(1217707419026877610559616570239 / 340282366920938463463374607431768211456 : ℚ), (608853709845601463470865409353 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-455135661664508669559198225377 / 340282366920938463463374607431768211456 : ℚ), (-455135661127051586858159070755 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(-1576669540962208284972496778287 / 340282366920938463463374607431768211456 : ℚ), (-788334770249894393305908332157 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(108029848498490425571741920105 / 21267647932558653966460912964485513216 : ℚ), (1728477576298575947085412382843 / 340282366920938463463374607431768211456 : ℚ)⟩, ⟨(390720531257977804125343090945 / 170141183460469231731687303715884105728 : ℚ), (390720531368141600820903345877 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(-1581756705216112012338359948951 / 340282366920938463463374607431768211456 : ℚ), (-790878352522432622187010861177 / 170141183460469231731687303715884105728 : ℚ)⟩, ⟨(40121498143388740805081381035 / 42535295865117307932921825928971026432 : ℚ), (80242996307459388774323048191 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(269328780750909979307605554483 / 340282366920938463463374607431768211456 : ℚ), (67332195193467555121016840765 / 85070591730234615865843651857942052864 : ℚ)⟩, ⟨(-6098233028552770483428451275 / 21267647932558653966460912964485513216 : ℚ), (-12196466056752794028519335133 / 42535295865117307932921825928971026432 : ℚ)⟩], (13724926727016501768617349805 / 21267647932558653966460912964485513216 : ℚ)⟩



































































































private def root120_checked_rounded : Model := ⟨[⟨root120_checked_rounded_q000, root120_checked_rounded_q001⟩, ⟨root120_checked_rounded_q002, root120_checked_rounded_q003⟩, ⟨root120_checked_rounded_q004, root120_checked_rounded_q005⟩, ⟨root120_checked_rounded_q006, root120_checked_rounded_q007⟩, ⟨root120_checked_rounded_q008, root120_checked_rounded_q009⟩, ⟨root120_checked_rounded_q010, root120_checked_rounded_q011⟩, ⟨root120_checked_rounded_q012, root120_checked_rounded_q013⟩, ⟨root120_checked_rounded_q014, root120_checked_rounded_q015⟩, ⟨root120_checked_rounded_q016, root120_checked_rounded_q017⟩, ⟨root120_checked_rounded_q018, root120_checked_rounded_q019⟩, ⟨root120_checked_rounded_q020, root120_checked_rounded_q021⟩, ⟨root120_checked_rounded_q022, root120_checked_rounded_q023⟩, ⟨root120_checked_rounded_q024, root120_checked_rounded_q025⟩, ⟨root120_checked_rounded_q026, root120_checked_rounded_q027⟩, ⟨root120_checked_rounded_q028, root120_checked_rounded_q029⟩, ⟨root120_checked_rounded_q030, root120_checked_rounded_q031⟩, ⟨root120_checked_rounded_q032, root120_checked_rounded_q033⟩, ⟨root120_checked_rounded_q034, root120_checked_rounded_q035⟩, ⟨root120_checked_rounded_q036, root120_checked_rounded_q037⟩, ⟨root120_checked_rounded_q038, root120_checked_rounded_q039⟩, ⟨root120_checked_rounded_q040, root120_checked_rounded_q041⟩, ⟨root120_checked_rounded_q042, root120_checked_rounded_q043⟩, ⟨root120_checked_rounded_q044, root120_checked_rounded_q045⟩, ⟨root120_checked_rounded_q046, root120_checked_rounded_q047⟩, ⟨root120_checked_rounded_q048, root120_checked_rounded_q049⟩, ⟨root120_checked_rounded_q050, root120_checked_rounded_q051⟩, ⟨root120_checked_rounded_q052, root120_checked_rounded_q053⟩, ⟨root120_checked_rounded_q054, root120_checked_rounded_q055⟩, ⟨root120_checked_rounded_q056, root120_checked_rounded_q057⟩, ⟨root120_checked_rounded_q058, root120_checked_rounded_q059⟩, ⟨root120_checked_rounded_q060, root120_checked_rounded_q061⟩, ⟨root120_checked_rounded_q062, root120_checked_rounded_q063⟩, ⟨root120_checked_rounded_q064, root120_checked_rounded_q065⟩, ⟨root120_checked_rounded_q066, root120_checked_rounded_q067⟩, ⟨root120_checked_rounded_q068, root120_checked_rounded_q069⟩, ⟨root120_checked_rounded_q070, root120_checked_rounded_q071⟩, ⟨root120_checked_rounded_q072, root120_checked_rounded_q073⟩, ⟨root120_checked_rounded_q074, root120_checked_rounded_q075⟩, ⟨root120_checked_rounded_q076, root120_checked_rounded_q077⟩, ⟨root120_checked_rounded_q078, root120_checked_rounded_q079⟩, ⟨root120_checked_rounded_q080, root120_checked_rounded_q081⟩, ⟨root120_checked_rounded_q082, root120_checked_rounded_q083⟩, ⟨root120_checked_rounded_q084, root120_checked_rounded_q085⟩, ⟨root120_checked_rounded_q086, root120_checked_rounded_q087⟩, ⟨root120_checked_rounded_q088, root120_checked_rounded_q089⟩, ⟨root120_checked_rounded_q090, root120_checked_rounded_q091⟩, ⟨root120_checked_rounded_q092, root120_checked_rounded_q093⟩, ⟨root120_checked_rounded_q094, root120_checked_rounded_q095⟩, ⟨root120_checked_rounded_q096, root120_checked_rounded_q097⟩], root120_checked_rounded_q098⟩
private theorem root120_checked_rounded_eq : root120_checked_rounded = rounded := by
  simp only [root120_checked_rounded, rounded, root120_checked_rounded_q000_eq, root120_checked_rounded_q001_eq, root120_checked_rounded_q002_eq, root120_checked_rounded_q003_eq, root120_checked_rounded_q004_eq, root120_checked_rounded_q005_eq, root120_checked_rounded_q006_eq, root120_checked_rounded_q007_eq, root120_checked_rounded_q008_eq, root120_checked_rounded_q009_eq, root120_checked_rounded_q010_eq, root120_checked_rounded_q011_eq, root120_checked_rounded_q012_eq, root120_checked_rounded_q013_eq, root120_checked_rounded_q014_eq, root120_checked_rounded_q015_eq, root120_checked_rounded_q016_eq, root120_checked_rounded_q017_eq, root120_checked_rounded_q018_eq, root120_checked_rounded_q019_eq, root120_checked_rounded_q020_eq, root120_checked_rounded_q021_eq, root120_checked_rounded_q022_eq, root120_checked_rounded_q023_eq, root120_checked_rounded_q024_eq, root120_checked_rounded_q025_eq, root120_checked_rounded_q026_eq, root120_checked_rounded_q027_eq, root120_checked_rounded_q028_eq, root120_checked_rounded_q029_eq, root120_checked_rounded_q030_eq, root120_checked_rounded_q031_eq, root120_checked_rounded_q032_eq, root120_checked_rounded_q033_eq, root120_checked_rounded_q034_eq, root120_checked_rounded_q035_eq, root120_checked_rounded_q036_eq, root120_checked_rounded_q037_eq, root120_checked_rounded_q038_eq, root120_checked_rounded_q039_eq, root120_checked_rounded_q040_eq, root120_checked_rounded_q041_eq, root120_checked_rounded_q042_eq, root120_checked_rounded_q043_eq, root120_checked_rounded_q044_eq, root120_checked_rounded_q045_eq, root120_checked_rounded_q046_eq, root120_checked_rounded_q047_eq, root120_checked_rounded_q048_eq, root120_checked_rounded_q049_eq, root120_checked_rounded_q050_eq, root120_checked_rounded_q051_eq, root120_checked_rounded_q052_eq, root120_checked_rounded_q053_eq, root120_checked_rounded_q054_eq, root120_checked_rounded_q055_eq, root120_checked_rounded_q056_eq, root120_checked_rounded_q057_eq, root120_checked_rounded_q058_eq, root120_checked_rounded_q059_eq, root120_checked_rounded_q060_eq, root120_checked_rounded_q061_eq, root120_checked_rounded_q062_eq, root120_checked_rounded_q063_eq, root120_checked_rounded_q064_eq, root120_checked_rounded_q065_eq, root120_checked_rounded_q066_eq, root120_checked_rounded_q067_eq, root120_checked_rounded_q068_eq, root120_checked_rounded_q069_eq, root120_checked_rounded_q070_eq, root120_checked_rounded_q071_eq, root120_checked_rounded_q072_eq, root120_checked_rounded_q073_eq, root120_checked_rounded_q074_eq, root120_checked_rounded_q075_eq, root120_checked_rounded_q076_eq, root120_checked_rounded_q077_eq, root120_checked_rounded_q078_eq, root120_checked_rounded_q079_eq, root120_checked_rounded_q080_eq, root120_checked_rounded_q081_eq, root120_checked_rounded_q082_eq, root120_checked_rounded_q083_eq, root120_checked_rounded_q084_eq, root120_checked_rounded_q085_eq, root120_checked_rounded_q086_eq, root120_checked_rounded_q087_eq, root120_checked_rounded_q088_eq, root120_checked_rounded_q089_eq, root120_checked_rounded_q090_eq, root120_checked_rounded_q091_eq, root120_checked_rounded_q092_eq, root120_checked_rounded_q093_eq, root120_checked_rounded_q094_eq, root120_checked_rounded_q095_eq, root120_checked_rounded_q096_eq, root120_checked_rounded_q097_eq, root120_checked_rounded_q098_eq]

theorem rounded_eq : addConstant.round = rounded := by
  rw [← root120_checked_rounded_eq]
  decide +kernel

theorem model_eq : chunkModel 23 = rounded := by
  unfold chunkModel
  rw [split_eq, ce049, linear_eq, constant_eq, addContour_eq, addLinear_eq, addConstant_eq, rounded_eq]


end Li2Lean.P0.CA.Pinned.ModelState23

end
