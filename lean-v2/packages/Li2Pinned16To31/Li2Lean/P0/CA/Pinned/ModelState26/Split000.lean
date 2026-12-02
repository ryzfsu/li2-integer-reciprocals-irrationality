/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.ModelState26.Split000.Root121Literal000
public import Li2Lean.P0.CA.Pinned.Root120CheckedGcdLiteral
public import Li2Lean.P0.CA.Pinned.ModelState26.BridgeCore

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.ModelState26
open Li2Lean.P0.CA.Pinned

def s000 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def tail000 : List (ℚ × ℚ) := []



private def root120_checked_s000 : Split := ⟨root120_checked_s000_q000, root120_checked_s000_q001, ⟨[], root120_checked_s000_q002⟩, true⟩
private theorem root120_checked_s000_eq : root120_checked_s000 = s000 := by
  simp only [root120_checked_s000, s000, root120_checked_s000_q000_eq, root120_checked_s000_q001_eq, root120_checked_s000_q002_eq]

theorem se000 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail000 = s000 := by
  rw [← root120_checked_s000_eq]
  decide +kernel

def s001 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t001 : ℚ × ℚ := ((0 / 1 : ℚ), (175 / 32 : ℚ))
def tail001 : List (ℚ × ℚ) := t001 :: tail000



private def root120_checked_s001 : Split := ⟨root120_checked_s001_q000, root120_checked_s001_q001, ⟨[], root120_checked_s001_q002⟩, true⟩
private theorem root120_checked_s001_eq : root120_checked_s001 = s001 := by
  simp only [root120_checked_s001, s001, root120_checked_s001_q000_eq, root120_checked_s001_q001_eq, root120_checked_s001_q002_eq]

theorem sr001 : splitStep t001 s000 = s001 := by
  rw [← root120_checked_s001_eq]
  decide +kernel
theorem se001 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail001 = s001 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t001 :: tail000) = s001
  rw [split_cons, se000]
  exact sr001

def s002 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t002 : ℚ × ℚ := ((0 / 1 : ℚ), (11 / 2 : ℚ))
def tail002 : List (ℚ × ℚ) := t002 :: tail001



private def root120_checked_s002 : Split := ⟨root120_checked_s002_q000, root120_checked_s002_q001, ⟨[], root120_checked_s002_q002⟩, true⟩
private theorem root120_checked_s002_eq : root120_checked_s002 = s002 := by
  simp only [root120_checked_s002, s002, root120_checked_s002_q000_eq, root120_checked_s002_q001_eq, root120_checked_s002_q002_eq]

theorem sr002 : splitStep t002 s001 = s002 := by
  rw [← root120_checked_s002_eq]
  decide +kernel
theorem se002 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail002 = s002 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t002 :: tail001) = s002
  rw [split_cons, se001]
  exact sr002

def s003 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t003 : ℚ × ℚ := ((0 / 1 : ℚ), (87 / 16 : ℚ))
def tail003 : List (ℚ × ℚ) := t003 :: tail002



private def root120_checked_s003 : Split := ⟨root120_checked_s003_q000, root120_checked_s003_q001, ⟨[], root120_checked_s003_q002⟩, true⟩
private theorem root120_checked_s003_eq : root120_checked_s003 = s003 := by
  simp only [root120_checked_s003, s003, root120_checked_s003_q000_eq, root120_checked_s003_q001_eq, root120_checked_s003_q002_eq]

theorem sr003 : splitStep t003 s002 = s003 := by
  rw [← root120_checked_s003_eq]
  decide +kernel
theorem se003 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail003 = s003 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t003 :: tail002) = s003
  rw [split_cons, se002]
  exact sr003

def s004 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t004 : ℚ × ℚ := ((0 / 1 : ℚ), (175 / 32 : ℚ))
def tail004 : List (ℚ × ℚ) := t004 :: tail003



private def root120_checked_s004 : Split := ⟨root120_checked_s004_q000, root120_checked_s004_q001, ⟨[], root120_checked_s004_q002⟩, true⟩
private theorem root120_checked_s004_eq : root120_checked_s004 = s004 := by
  simp only [root120_checked_s004, s004, root120_checked_s004_q000_eq, root120_checked_s004_q001_eq, root120_checked_s004_q002_eq]

theorem sr004 : splitStep t004 s003 = s004 := by
  rw [← root120_checked_s004_eq]
  decide +kernel
theorem se004 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail004 = s004 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t004 :: tail003) = s004
  rw [split_cons, se003]
  exact sr004

def s005 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t005 : ℚ × ℚ := ((0 / 1 : ℚ), (173 / 32 : ℚ))
def tail005 : List (ℚ × ℚ) := t005 :: tail004



private def root120_checked_s005 : Split := ⟨root120_checked_s005_q000, root120_checked_s005_q001, ⟨[], root120_checked_s005_q002⟩, true⟩
private theorem root120_checked_s005_eq : root120_checked_s005 = s005 := by
  simp only [root120_checked_s005, s005, root120_checked_s005_q000_eq, root120_checked_s005_q001_eq, root120_checked_s005_q002_eq]

theorem sr005 : splitStep t005 s004 = s005 := by
  rw [← root120_checked_s005_eq]
  decide +kernel
theorem se005 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail005 = s005 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t005 :: tail004) = s005
  rw [split_cons, se004]
  exact sr005

def s006 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t006 : ℚ × ℚ := ((0 / 1 : ℚ), (87 / 16 : ℚ))
def tail006 : List (ℚ × ℚ) := t006 :: tail005



private def root120_checked_s006 : Split := ⟨root120_checked_s006_q000, root120_checked_s006_q001, ⟨[], root120_checked_s006_q002⟩, true⟩
private theorem root120_checked_s006_eq : root120_checked_s006 = s006 := by
  simp only [root120_checked_s006, s006, root120_checked_s006_q000_eq, root120_checked_s006_q001_eq, root120_checked_s006_q002_eq]

theorem sr006 : splitStep t006 s005 = s006 := by
  rw [← root120_checked_s006_eq]
  decide +kernel
theorem se006 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail006 = s006 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t006 :: tail005) = s006
  rw [split_cons, se005]
  exact sr006

def s007 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t007 : ℚ × ℚ := ((0 / 1 : ℚ), (43 / 8 : ℚ))
def tail007 : List (ℚ × ℚ) := t007 :: tail006



private def root120_checked_s007 : Split := ⟨root120_checked_s007_q000, root120_checked_s007_q001, ⟨[], root120_checked_s007_q002⟩, true⟩
private theorem root120_checked_s007_eq : root120_checked_s007 = s007 := by
  simp only [root120_checked_s007, s007, root120_checked_s007_q000_eq, root120_checked_s007_q001_eq, root120_checked_s007_q002_eq]

theorem sr007 : splitStep t007 s006 = s007 := by
  rw [← root120_checked_s007_eq]
  decide +kernel
theorem se007 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail007 = s007 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t007 :: tail006) = s007
  rw [split_cons, se006]
  exact sr007

def s008 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t008 : ℚ × ℚ := ((0 / 1 : ℚ), (173 / 32 : ℚ))
def tail008 : List (ℚ × ℚ) := t008 :: tail007



private def root120_checked_s008 : Split := ⟨root120_checked_s008_q000, root120_checked_s008_q001, ⟨[], root120_checked_s008_q002⟩, true⟩
private theorem root120_checked_s008_eq : root120_checked_s008 = s008 := by
  simp only [root120_checked_s008, s008, root120_checked_s008_q000_eq, root120_checked_s008_q001_eq, root120_checked_s008_q002_eq]

theorem sr008 : splitStep t008 s007 = s008 := by
  rw [← root120_checked_s008_eq]
  decide +kernel
theorem se008 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail008 = s008 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t008 :: tail007) = s008
  rw [split_cons, se007]
  exact sr008

def s009 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t009 : ℚ × ℚ := ((0 / 1 : ℚ), (171 / 32 : ℚ))
def tail009 : List (ℚ × ℚ) := t009 :: tail008



private def root120_checked_s009 : Split := ⟨root120_checked_s009_q000, root120_checked_s009_q001, ⟨[], root120_checked_s009_q002⟩, true⟩
private theorem root120_checked_s009_eq : root120_checked_s009 = s009 := by
  simp only [root120_checked_s009, s009, root120_checked_s009_q000_eq, root120_checked_s009_q001_eq, root120_checked_s009_q002_eq]

theorem sr009 : splitStep t009 s008 = s009 := by
  rw [← root120_checked_s009_eq]
  decide +kernel
theorem se009 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail009 = s009 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t009 :: tail008) = s009
  rw [split_cons, se008]
  exact sr009

def s010 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t010 : ℚ × ℚ := ((0 / 1 : ℚ), (43 / 8 : ℚ))
def tail010 : List (ℚ × ℚ) := t010 :: tail009



private def root120_checked_s010 : Split := ⟨root120_checked_s010_q000, root120_checked_s010_q001, ⟨[], root120_checked_s010_q002⟩, true⟩
private theorem root120_checked_s010_eq : root120_checked_s010 = s010 := by
  simp only [root120_checked_s010, s010, root120_checked_s010_q000_eq, root120_checked_s010_q001_eq, root120_checked_s010_q002_eq]

theorem sr010 : splitStep t010 s009 = s010 := by
  rw [← root120_checked_s010_eq]
  decide +kernel
theorem se010 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail010 = s010 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t010 :: tail009) = s010
  rw [split_cons, se009]
  exact sr010

def s011 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t011 : ℚ × ℚ := ((0 / 1 : ℚ), (85 / 16 : ℚ))
def tail011 : List (ℚ × ℚ) := t011 :: tail010



private def root120_checked_s011 : Split := ⟨root120_checked_s011_q000, root120_checked_s011_q001, ⟨[], root120_checked_s011_q002⟩, true⟩
private theorem root120_checked_s011_eq : root120_checked_s011 = s011 := by
  simp only [root120_checked_s011, s011, root120_checked_s011_q000_eq, root120_checked_s011_q001_eq, root120_checked_s011_q002_eq]

theorem sr011 : splitStep t011 s010 = s011 := by
  rw [← root120_checked_s011_eq]
  decide +kernel
theorem se011 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail011 = s011 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t011 :: tail010) = s011
  rw [split_cons, se010]
  exact sr011

def s012 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t012 : ℚ × ℚ := ((0 / 1 : ℚ), (171 / 32 : ℚ))
def tail012 : List (ℚ × ℚ) := t012 :: tail011



private def root120_checked_s012 : Split := ⟨root120_checked_s012_q000, root120_checked_s012_q001, ⟨[], root120_checked_s012_q002⟩, true⟩
private theorem root120_checked_s012_eq : root120_checked_s012 = s012 := by
  simp only [root120_checked_s012, s012, root120_checked_s012_q000_eq, root120_checked_s012_q001_eq, root120_checked_s012_q002_eq]

theorem sr012 : splitStep t012 s011 = s012 := by
  rw [← root120_checked_s012_eq]
  decide +kernel
theorem se012 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail012 = s012 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t012 :: tail011) = s012
  rw [split_cons, se011]
  exact sr012

def s013 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t013 : ℚ × ℚ := ((0 / 1 : ℚ), (169 / 32 : ℚ))
def tail013 : List (ℚ × ℚ) := t013 :: tail012



private def root120_checked_s013 : Split := ⟨root120_checked_s013_q000, root120_checked_s013_q001, ⟨[], root120_checked_s013_q002⟩, true⟩
private theorem root120_checked_s013_eq : root120_checked_s013 = s013 := by
  simp only [root120_checked_s013, s013, root120_checked_s013_q000_eq, root120_checked_s013_q001_eq, root120_checked_s013_q002_eq]

theorem sr013 : splitStep t013 s012 = s013 := by
  rw [← root120_checked_s013_eq]
  decide +kernel
theorem se013 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail013 = s013 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t013 :: tail012) = s013
  rw [split_cons, se012]
  exact sr013

def s014 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t014 : ℚ × ℚ := ((0 / 1 : ℚ), (85 / 16 : ℚ))
def tail014 : List (ℚ × ℚ) := t014 :: tail013



private def root120_checked_s014 : Split := ⟨root120_checked_s014_q000, root120_checked_s014_q001, ⟨[], root120_checked_s014_q002⟩, true⟩
private theorem root120_checked_s014_eq : root120_checked_s014 = s014 := by
  simp only [root120_checked_s014, s014, root120_checked_s014_q000_eq, root120_checked_s014_q001_eq, root120_checked_s014_q002_eq]

theorem sr014 : splitStep t014 s013 = s014 := by
  rw [← root120_checked_s014_eq]
  decide +kernel
theorem se014 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail014 = s014 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t014 :: tail013) = s014
  rw [split_cons, se013]
  exact sr014

def s015 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t015 : ℚ × ℚ := ((0 / 1 : ℚ), (21 / 4 : ℚ))
def tail015 : List (ℚ × ℚ) := t015 :: tail014



private def root120_checked_s015 : Split := ⟨root120_checked_s015_q000, root120_checked_s015_q001, ⟨[], root120_checked_s015_q002⟩, true⟩
private theorem root120_checked_s015_eq : root120_checked_s015 = s015 := by
  simp only [root120_checked_s015, s015, root120_checked_s015_q000_eq, root120_checked_s015_q001_eq, root120_checked_s015_q002_eq]

theorem sr015 : splitStep t015 s014 = s015 := by
  rw [← root120_checked_s015_eq]
  decide +kernel
theorem se015 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail015 = s015 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t015 :: tail014) = s015
  rw [split_cons, se014]
  exact sr015

def s016 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t016 : ℚ × ℚ := ((0 / 1 : ℚ), (169 / 32 : ℚ))
def tail016 : List (ℚ × ℚ) := t016 :: tail015



private def root120_checked_s016 : Split := ⟨root120_checked_s016_q000, root120_checked_s016_q001, ⟨[], root120_checked_s016_q002⟩, true⟩
private theorem root120_checked_s016_eq : root120_checked_s016 = s016 := by
  simp only [root120_checked_s016, s016, root120_checked_s016_q000_eq, root120_checked_s016_q001_eq, root120_checked_s016_q002_eq]

theorem sr016 : splitStep t016 s015 = s016 := by
  rw [← root120_checked_s016_eq]
  decide +kernel
theorem se016 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail016 = s016 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t016 :: tail015) = s016
  rw [split_cons, se015]
  exact sr016

def s017 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t017 : ℚ × ℚ := ((0 / 1 : ℚ), (167 / 32 : ℚ))
def tail017 : List (ℚ × ℚ) := t017 :: tail016



private def root120_checked_s017 : Split := ⟨root120_checked_s017_q000, root120_checked_s017_q001, ⟨[], root120_checked_s017_q002⟩, true⟩
private theorem root120_checked_s017_eq : root120_checked_s017 = s017 := by
  simp only [root120_checked_s017, s017, root120_checked_s017_q000_eq, root120_checked_s017_q001_eq, root120_checked_s017_q002_eq]

theorem sr017 : splitStep t017 s016 = s017 := by
  rw [← root120_checked_s017_eq]
  decide +kernel
theorem se017 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail017 = s017 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t017 :: tail016) = s017
  rw [split_cons, se016]
  exact sr017

def s018 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t018 : ℚ × ℚ := ((0 / 1 : ℚ), (21 / 4 : ℚ))
def tail018 : List (ℚ × ℚ) := t018 :: tail017



private def root120_checked_s018 : Split := ⟨root120_checked_s018_q000, root120_checked_s018_q001, ⟨[], root120_checked_s018_q002⟩, true⟩
private theorem root120_checked_s018_eq : root120_checked_s018 = s018 := by
  simp only [root120_checked_s018, s018, root120_checked_s018_q000_eq, root120_checked_s018_q001_eq, root120_checked_s018_q002_eq]

theorem sr018 : splitStep t018 s017 = s018 := by
  rw [← root120_checked_s018_eq]
  decide +kernel
theorem se018 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail018 = s018 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t018 :: tail017) = s018
  rw [split_cons, se017]
  exact sr018

def s019 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t019 : ℚ × ℚ := ((0 / 1 : ℚ), (83 / 16 : ℚ))
def tail019 : List (ℚ × ℚ) := t019 :: tail018



private def root120_checked_s019 : Split := ⟨root120_checked_s019_q000, root120_checked_s019_q001, ⟨[], root120_checked_s019_q002⟩, true⟩
private theorem root120_checked_s019_eq : root120_checked_s019 = s019 := by
  simp only [root120_checked_s019, s019, root120_checked_s019_q000_eq, root120_checked_s019_q001_eq, root120_checked_s019_q002_eq]

theorem sr019 : splitStep t019 s018 = s019 := by
  rw [← root120_checked_s019_eq]
  decide +kernel
theorem se019 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail019 = s019 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t019 :: tail018) = s019
  rw [split_cons, se018]
  exact sr019

def s020 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t020 : ℚ × ℚ := ((0 / 1 : ℚ), (167 / 32 : ℚ))
def tail020 : List (ℚ × ℚ) := t020 :: tail019



private def root120_checked_s020 : Split := ⟨root120_checked_s020_q000, root120_checked_s020_q001, ⟨[], root120_checked_s020_q002⟩, true⟩
private theorem root120_checked_s020_eq : root120_checked_s020 = s020 := by
  simp only [root120_checked_s020, s020, root120_checked_s020_q000_eq, root120_checked_s020_q001_eq, root120_checked_s020_q002_eq]

theorem sr020 : splitStep t020 s019 = s020 := by
  rw [← root120_checked_s020_eq]
  decide +kernel
theorem se020 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail020 = s020 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t020 :: tail019) = s020
  rw [split_cons, se019]
  exact sr020

def s021 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t021 : ℚ × ℚ := ((0 / 1 : ℚ), (165 / 32 : ℚ))
def tail021 : List (ℚ × ℚ) := t021 :: tail020



private def root120_checked_s021 : Split := ⟨root120_checked_s021_q000, root120_checked_s021_q001, ⟨[], root120_checked_s021_q002⟩, true⟩
private theorem root120_checked_s021_eq : root120_checked_s021 = s021 := by
  simp only [root120_checked_s021, s021, root120_checked_s021_q000_eq, root120_checked_s021_q001_eq, root120_checked_s021_q002_eq]

theorem sr021 : splitStep t021 s020 = s021 := by
  rw [← root120_checked_s021_eq]
  decide +kernel
theorem se021 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail021 = s021 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t021 :: tail020) = s021
  rw [split_cons, se020]
  exact sr021

def s022 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t022 : ℚ × ℚ := ((0 / 1 : ℚ), (83 / 16 : ℚ))
def tail022 : List (ℚ × ℚ) := t022 :: tail021



private def root120_checked_s022 : Split := ⟨root120_checked_s022_q000, root120_checked_s022_q001, ⟨[], root120_checked_s022_q002⟩, true⟩
private theorem root120_checked_s022_eq : root120_checked_s022 = s022 := by
  simp only [root120_checked_s022, s022, root120_checked_s022_q000_eq, root120_checked_s022_q001_eq, root120_checked_s022_q002_eq]

theorem sr022 : splitStep t022 s021 = s022 := by
  rw [← root120_checked_s022_eq]
  decide +kernel
theorem se022 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail022 = s022 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t022 :: tail021) = s022
  rw [split_cons, se021]
  exact sr022

def s023 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t023 : ℚ × ℚ := ((0 / 1 : ℚ), (41 / 8 : ℚ))
def tail023 : List (ℚ × ℚ) := t023 :: tail022



private def root120_checked_s023 : Split := ⟨root120_checked_s023_q000, root120_checked_s023_q001, ⟨[], root120_checked_s023_q002⟩, true⟩
private theorem root120_checked_s023_eq : root120_checked_s023 = s023 := by
  simp only [root120_checked_s023, s023, root120_checked_s023_q000_eq, root120_checked_s023_q001_eq, root120_checked_s023_q002_eq]

theorem sr023 : splitStep t023 s022 = s023 := by
  rw [← root120_checked_s023_eq]
  decide +kernel
theorem se023 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail023 = s023 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t023 :: tail022) = s023
  rw [split_cons, se022]
  exact sr023

def s024 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t024 : ℚ × ℚ := ((0 / 1 : ℚ), (165 / 32 : ℚ))
def tail024 : List (ℚ × ℚ) := t024 :: tail023



private def root120_checked_s024 : Split := ⟨root120_checked_s024_q000, root120_checked_s024_q001, ⟨[], root120_checked_s024_q002⟩, true⟩
private theorem root120_checked_s024_eq : root120_checked_s024 = s024 := by
  simp only [root120_checked_s024, s024, root120_checked_s024_q000_eq, root120_checked_s024_q001_eq, root120_checked_s024_q002_eq]

theorem sr024 : splitStep t024 s023 = s024 := by
  rw [← root120_checked_s024_eq]
  decide +kernel
theorem se024 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail024 = s024 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t024 :: tail023) = s024
  rw [split_cons, se023]
  exact sr024

def s025 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t025 : ℚ × ℚ := ((0 / 1 : ℚ), (163 / 32 : ℚ))
def tail025 : List (ℚ × ℚ) := t025 :: tail024



private def root120_checked_s025 : Split := ⟨root120_checked_s025_q000, root120_checked_s025_q001, ⟨[], root120_checked_s025_q002⟩, true⟩
private theorem root120_checked_s025_eq : root120_checked_s025 = s025 := by
  simp only [root120_checked_s025, s025, root120_checked_s025_q000_eq, root120_checked_s025_q001_eq, root120_checked_s025_q002_eq]

theorem sr025 : splitStep t025 s024 = s025 := by
  rw [← root120_checked_s025_eq]
  decide +kernel
theorem se025 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail025 = s025 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t025 :: tail024) = s025
  rw [split_cons, se024]
  exact sr025

def s026 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t026 : ℚ × ℚ := ((0 / 1 : ℚ), (41 / 8 : ℚ))
def tail026 : List (ℚ × ℚ) := t026 :: tail025



private def root120_checked_s026 : Split := ⟨root120_checked_s026_q000, root120_checked_s026_q001, ⟨[], root120_checked_s026_q002⟩, true⟩
private theorem root120_checked_s026_eq : root120_checked_s026 = s026 := by
  simp only [root120_checked_s026, s026, root120_checked_s026_q000_eq, root120_checked_s026_q001_eq, root120_checked_s026_q002_eq]

theorem sr026 : splitStep t026 s025 = s026 := by
  rw [← root120_checked_s026_eq]
  decide +kernel
theorem se026 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail026 = s026 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t026 :: tail025) = s026
  rw [split_cons, se025]
  exact sr026

def s027 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t027 : ℚ × ℚ := ((0 / 1 : ℚ), (81 / 16 : ℚ))
def tail027 : List (ℚ × ℚ) := t027 :: tail026



private def root120_checked_s027 : Split := ⟨root120_checked_s027_q000, root120_checked_s027_q001, ⟨[], root120_checked_s027_q002⟩, true⟩
private theorem root120_checked_s027_eq : root120_checked_s027 = s027 := by
  simp only [root120_checked_s027, s027, root120_checked_s027_q000_eq, root120_checked_s027_q001_eq, root120_checked_s027_q002_eq]

theorem sr027 : splitStep t027 s026 = s027 := by
  rw [← root120_checked_s027_eq]
  decide +kernel
theorem se027 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail027 = s027 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t027 :: tail026) = s027
  rw [split_cons, se026]
  exact sr027

def s028 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t028 : ℚ × ℚ := ((0 / 1 : ℚ), (163 / 32 : ℚ))
def tail028 : List (ℚ × ℚ) := t028 :: tail027



private def root120_checked_s028 : Split := ⟨root120_checked_s028_q000, root120_checked_s028_q001, ⟨[], root120_checked_s028_q002⟩, true⟩
private theorem root120_checked_s028_eq : root120_checked_s028 = s028 := by
  simp only [root120_checked_s028, s028, root120_checked_s028_q000_eq, root120_checked_s028_q001_eq, root120_checked_s028_q002_eq]

theorem sr028 : splitStep t028 s027 = s028 := by
  rw [← root120_checked_s028_eq]
  decide +kernel
theorem se028 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail028 = s028 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t028 :: tail027) = s028
  rw [split_cons, se027]
  exact sr028

def s029 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t029 : ℚ × ℚ := ((0 / 1 : ℚ), (161 / 32 : ℚ))
def tail029 : List (ℚ × ℚ) := t029 :: tail028



private def root120_checked_s029 : Split := ⟨root120_checked_s029_q000, root120_checked_s029_q001, ⟨[], root120_checked_s029_q002⟩, true⟩
private theorem root120_checked_s029_eq : root120_checked_s029 = s029 := by
  simp only [root120_checked_s029, s029, root120_checked_s029_q000_eq, root120_checked_s029_q001_eq, root120_checked_s029_q002_eq]

theorem sr029 : splitStep t029 s028 = s029 := by
  rw [← root120_checked_s029_eq]
  decide +kernel
theorem se029 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail029 = s029 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t029 :: tail028) = s029
  rw [split_cons, se028]
  exact sr029

def s030 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t030 : ℚ × ℚ := ((0 / 1 : ℚ), (81 / 16 : ℚ))
def tail030 : List (ℚ × ℚ) := t030 :: tail029



private def root120_checked_s030 : Split := ⟨root120_checked_s030_q000, root120_checked_s030_q001, ⟨[], root120_checked_s030_q002⟩, true⟩
private theorem root120_checked_s030_eq : root120_checked_s030 = s030 := by
  simp only [root120_checked_s030, s030, root120_checked_s030_q000_eq, root120_checked_s030_q001_eq, root120_checked_s030_q002_eq]

theorem sr030 : splitStep t030 s029 = s030 := by
  rw [← root120_checked_s030_eq]
  decide +kernel
theorem se030 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail030 = s030 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t030 :: tail029) = s030
  rw [split_cons, se029]
  exact sr030

def s031 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t031 : ℚ × ℚ := ((0 / 1 : ℚ), (5 / 1 : ℚ))
def tail031 : List (ℚ × ℚ) := t031 :: tail030



private def root120_checked_s031 : Split := ⟨root120_checked_s031_q000, root120_checked_s031_q001, ⟨[], root120_checked_s031_q002⟩, true⟩
private theorem root120_checked_s031_eq : root120_checked_s031 = s031 := by
  simp only [root120_checked_s031, s031, root120_checked_s031_q000_eq, root120_checked_s031_q001_eq, root120_checked_s031_q002_eq]

theorem sr031 : splitStep t031 s030 = s031 := by
  rw [← root120_checked_s031_eq]
  decide +kernel
theorem se031 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail031 = s031 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t031 :: tail030) = s031
  rw [split_cons, se030]
  exact sr031

def s032 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t032 : ℚ × ℚ := ((0 / 1 : ℚ), (161 / 32 : ℚ))
def tail032 : List (ℚ × ℚ) := t032 :: tail031



private def root120_checked_s032 : Split := ⟨root120_checked_s032_q000, root120_checked_s032_q001, ⟨[], root120_checked_s032_q002⟩, true⟩
private theorem root120_checked_s032_eq : root120_checked_s032 = s032 := by
  simp only [root120_checked_s032, s032, root120_checked_s032_q000_eq, root120_checked_s032_q001_eq, root120_checked_s032_q002_eq]

theorem sr032 : splitStep t032 s031 = s032 := by
  rw [← root120_checked_s032_eq]
  decide +kernel
theorem se032 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail032 = s032 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t032 :: tail031) = s032
  rw [split_cons, se031]
  exact sr032

def s033 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t033 : ℚ × ℚ := ((0 / 1 : ℚ), (159 / 32 : ℚ))
def tail033 : List (ℚ × ℚ) := t033 :: tail032



private def root120_checked_s033 : Split := ⟨root120_checked_s033_q000, root120_checked_s033_q001, ⟨[], root120_checked_s033_q002⟩, true⟩
private theorem root120_checked_s033_eq : root120_checked_s033 = s033 := by
  simp only [root120_checked_s033, s033, root120_checked_s033_q000_eq, root120_checked_s033_q001_eq, root120_checked_s033_q002_eq]

theorem sr033 : splitStep t033 s032 = s033 := by
  rw [← root120_checked_s033_eq]
  decide +kernel
theorem se033 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail033 = s033 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t033 :: tail032) = s033
  rw [split_cons, se032]
  exact sr033

def s034 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t034 : ℚ × ℚ := ((0 / 1 : ℚ), (5 / 1 : ℚ))
def tail034 : List (ℚ × ℚ) := t034 :: tail033



private def root120_checked_s034 : Split := ⟨root120_checked_s034_q000, root120_checked_s034_q001, ⟨[], root120_checked_s034_q002⟩, true⟩
private theorem root120_checked_s034_eq : root120_checked_s034 = s034 := by
  simp only [root120_checked_s034, s034, root120_checked_s034_q000_eq, root120_checked_s034_q001_eq, root120_checked_s034_q002_eq]

theorem sr034 : splitStep t034 s033 = s034 := by
  rw [← root120_checked_s034_eq]
  decide +kernel
theorem se034 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail034 = s034 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t034 :: tail033) = s034
  rw [split_cons, se033]
  exact sr034

def s035 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t035 : ℚ × ℚ := ((0 / 1 : ℚ), (79 / 16 : ℚ))
def tail035 : List (ℚ × ℚ) := t035 :: tail034



private def root120_checked_s035 : Split := ⟨root120_checked_s035_q000, root120_checked_s035_q001, ⟨[], root120_checked_s035_q002⟩, true⟩
private theorem root120_checked_s035_eq : root120_checked_s035 = s035 := by
  simp only [root120_checked_s035, s035, root120_checked_s035_q000_eq, root120_checked_s035_q001_eq, root120_checked_s035_q002_eq]

theorem sr035 : splitStep t035 s034 = s035 := by
  rw [← root120_checked_s035_eq]
  decide +kernel
theorem se035 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail035 = s035 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t035 :: tail034) = s035
  rw [split_cons, se034]
  exact sr035

def s036 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t036 : ℚ × ℚ := ((0 / 1 : ℚ), (159 / 32 : ℚ))
def tail036 : List (ℚ × ℚ) := t036 :: tail035



private def root120_checked_s036 : Split := ⟨root120_checked_s036_q000, root120_checked_s036_q001, ⟨[], root120_checked_s036_q002⟩, true⟩
private theorem root120_checked_s036_eq : root120_checked_s036 = s036 := by
  simp only [root120_checked_s036, s036, root120_checked_s036_q000_eq, root120_checked_s036_q001_eq, root120_checked_s036_q002_eq]

theorem sr036 : splitStep t036 s035 = s036 := by
  rw [← root120_checked_s036_eq]
  decide +kernel
theorem se036 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail036 = s036 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t036 :: tail035) = s036
  rw [split_cons, se035]
  exact sr036

def s037 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t037 : ℚ × ℚ := ((0 / 1 : ℚ), (157 / 32 : ℚ))
def tail037 : List (ℚ × ℚ) := t037 :: tail036



private def root120_checked_s037 : Split := ⟨root120_checked_s037_q000, root120_checked_s037_q001, ⟨[], root120_checked_s037_q002⟩, true⟩
private theorem root120_checked_s037_eq : root120_checked_s037 = s037 := by
  simp only [root120_checked_s037, s037, root120_checked_s037_q000_eq, root120_checked_s037_q001_eq, root120_checked_s037_q002_eq]

theorem sr037 : splitStep t037 s036 = s037 := by
  rw [← root120_checked_s037_eq]
  decide +kernel
theorem se037 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail037 = s037 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t037 :: tail036) = s037
  rw [split_cons, se036]
  exact sr037

def s038 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t038 : ℚ × ℚ := ((0 / 1 : ℚ), (79 / 16 : ℚ))
def tail038 : List (ℚ × ℚ) := t038 :: tail037



private def root120_checked_s038 : Split := ⟨root120_checked_s038_q000, root120_checked_s038_q001, ⟨[], root120_checked_s038_q002⟩, true⟩
private theorem root120_checked_s038_eq : root120_checked_s038 = s038 := by
  simp only [root120_checked_s038, s038, root120_checked_s038_q000_eq, root120_checked_s038_q001_eq, root120_checked_s038_q002_eq]

theorem sr038 : splitStep t038 s037 = s038 := by
  rw [← root120_checked_s038_eq]
  decide +kernel
theorem se038 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail038 = s038 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t038 :: tail037) = s038
  rw [split_cons, se037]
  exact sr038

def s039 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t039 : ℚ × ℚ := ((0 / 1 : ℚ), (39 / 8 : ℚ))
def tail039 : List (ℚ × ℚ) := t039 :: tail038



private def root120_checked_s039 : Split := ⟨root120_checked_s039_q000, root120_checked_s039_q001, ⟨[], root120_checked_s039_q002⟩, true⟩
private theorem root120_checked_s039_eq : root120_checked_s039 = s039 := by
  simp only [root120_checked_s039, s039, root120_checked_s039_q000_eq, root120_checked_s039_q001_eq, root120_checked_s039_q002_eq]

theorem sr039 : splitStep t039 s038 = s039 := by
  rw [← root120_checked_s039_eq]
  decide +kernel
theorem se039 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail039 = s039 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t039 :: tail038) = s039
  rw [split_cons, se038]
  exact sr039

def s040 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t040 : ℚ × ℚ := ((0 / 1 : ℚ), (157 / 32 : ℚ))
def tail040 : List (ℚ × ℚ) := t040 :: tail039



private def root120_checked_s040 : Split := ⟨root120_checked_s040_q000, root120_checked_s040_q001, ⟨[], root120_checked_s040_q002⟩, true⟩
private theorem root120_checked_s040_eq : root120_checked_s040 = s040 := by
  simp only [root120_checked_s040, s040, root120_checked_s040_q000_eq, root120_checked_s040_q001_eq, root120_checked_s040_q002_eq]

theorem sr040 : splitStep t040 s039 = s040 := by
  rw [← root120_checked_s040_eq]
  decide +kernel
theorem se040 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail040 = s040 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t040 :: tail039) = s040
  rw [split_cons, se039]
  exact sr040

def s041 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t041 : ℚ × ℚ := ((0 / 1 : ℚ), (155 / 32 : ℚ))
def tail041 : List (ℚ × ℚ) := t041 :: tail040



private def root120_checked_s041 : Split := ⟨root120_checked_s041_q000, root120_checked_s041_q001, ⟨[], root120_checked_s041_q002⟩, true⟩
private theorem root120_checked_s041_eq : root120_checked_s041 = s041 := by
  simp only [root120_checked_s041, s041, root120_checked_s041_q000_eq, root120_checked_s041_q001_eq, root120_checked_s041_q002_eq]

theorem sr041 : splitStep t041 s040 = s041 := by
  rw [← root120_checked_s041_eq]
  decide +kernel
theorem se041 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail041 = s041 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t041 :: tail040) = s041
  rw [split_cons, se040]
  exact sr041

def s042 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t042 : ℚ × ℚ := ((0 / 1 : ℚ), (39 / 8 : ℚ))
def tail042 : List (ℚ × ℚ) := t042 :: tail041



private def root120_checked_s042 : Split := ⟨root120_checked_s042_q000, root120_checked_s042_q001, ⟨[], root120_checked_s042_q002⟩, true⟩
private theorem root120_checked_s042_eq : root120_checked_s042 = s042 := by
  simp only [root120_checked_s042, s042, root120_checked_s042_q000_eq, root120_checked_s042_q001_eq, root120_checked_s042_q002_eq]

theorem sr042 : splitStep t042 s041 = s042 := by
  rw [← root120_checked_s042_eq]
  decide +kernel
theorem se042 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail042 = s042 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t042 :: tail041) = s042
  rw [split_cons, se041]
  exact sr042

def s043 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t043 : ℚ × ℚ := ((0 / 1 : ℚ), (77 / 16 : ℚ))
def tail043 : List (ℚ × ℚ) := t043 :: tail042



private def root120_checked_s043 : Split := ⟨root120_checked_s043_q000, root120_checked_s043_q001, ⟨[], root120_checked_s043_q002⟩, true⟩
private theorem root120_checked_s043_eq : root120_checked_s043 = s043 := by
  simp only [root120_checked_s043, s043, root120_checked_s043_q000_eq, root120_checked_s043_q001_eq, root120_checked_s043_q002_eq]

theorem sr043 : splitStep t043 s042 = s043 := by
  rw [← root120_checked_s043_eq]
  decide +kernel
theorem se043 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail043 = s043 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t043 :: tail042) = s043
  rw [split_cons, se042]
  exact sr043

def s044 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t044 : ℚ × ℚ := ((0 / 1 : ℚ), (155 / 32 : ℚ))
def tail044 : List (ℚ × ℚ) := t044 :: tail043



private def root120_checked_s044 : Split := ⟨root120_checked_s044_q000, root120_checked_s044_q001, ⟨[], root120_checked_s044_q002⟩, true⟩
private theorem root120_checked_s044_eq : root120_checked_s044 = s044 := by
  simp only [root120_checked_s044, s044, root120_checked_s044_q000_eq, root120_checked_s044_q001_eq, root120_checked_s044_q002_eq]

theorem sr044 : splitStep t044 s043 = s044 := by
  rw [← root120_checked_s044_eq]
  decide +kernel
theorem se044 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail044 = s044 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t044 :: tail043) = s044
  rw [split_cons, se043]
  exact sr044

def s045 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t045 : ℚ × ℚ := ((0 / 1 : ℚ), (153 / 32 : ℚ))
def tail045 : List (ℚ × ℚ) := t045 :: tail044



private def root120_checked_s045 : Split := ⟨root120_checked_s045_q000, root120_checked_s045_q001, ⟨[], root120_checked_s045_q002⟩, true⟩
private theorem root120_checked_s045_eq : root120_checked_s045 = s045 := by
  simp only [root120_checked_s045, s045, root120_checked_s045_q000_eq, root120_checked_s045_q001_eq, root120_checked_s045_q002_eq]

theorem sr045 : splitStep t045 s044 = s045 := by
  rw [← root120_checked_s045_eq]
  decide +kernel
theorem se045 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail045 = s045 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t045 :: tail044) = s045
  rw [split_cons, se044]
  exact sr045

def s046 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t046 : ℚ × ℚ := ((0 / 1 : ℚ), (77 / 16 : ℚ))
def tail046 : List (ℚ × ℚ) := t046 :: tail045



private def root120_checked_s046 : Split := ⟨root120_checked_s046_q000, root120_checked_s046_q001, ⟨[], root120_checked_s046_q002⟩, true⟩
private theorem root120_checked_s046_eq : root120_checked_s046 = s046 := by
  simp only [root120_checked_s046, s046, root120_checked_s046_q000_eq, root120_checked_s046_q001_eq, root120_checked_s046_q002_eq]

theorem sr046 : splitStep t046 s045 = s046 := by
  rw [← root120_checked_s046_eq]
  decide +kernel
theorem se046 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail046 = s046 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t046 :: tail045) = s046
  rw [split_cons, se045]
  exact sr046

def s047 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t047 : ℚ × ℚ := ((0 / 1 : ℚ), (19 / 4 : ℚ))
def tail047 : List (ℚ × ℚ) := t047 :: tail046



private def root120_checked_s047 : Split := ⟨root120_checked_s047_q000, root120_checked_s047_q001, ⟨[], root120_checked_s047_q002⟩, true⟩
private theorem root120_checked_s047_eq : root120_checked_s047 = s047 := by
  simp only [root120_checked_s047, s047, root120_checked_s047_q000_eq, root120_checked_s047_q001_eq, root120_checked_s047_q002_eq]

theorem sr047 : splitStep t047 s046 = s047 := by
  rw [← root120_checked_s047_eq]
  decide +kernel
theorem se047 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail047 = s047 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t047 :: tail046) = s047
  rw [split_cons, se046]
  exact sr047

def s048 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t048 : ℚ × ℚ := ((0 / 1 : ℚ), (153 / 32 : ℚ))
def tail048 : List (ℚ × ℚ) := t048 :: tail047



private def root120_checked_s048 : Split := ⟨root120_checked_s048_q000, root120_checked_s048_q001, ⟨[], root120_checked_s048_q002⟩, true⟩
private theorem root120_checked_s048_eq : root120_checked_s048 = s048 := by
  simp only [root120_checked_s048, s048, root120_checked_s048_q000_eq, root120_checked_s048_q001_eq, root120_checked_s048_q002_eq]

theorem sr048 : splitStep t048 s047 = s048 := by
  rw [← root120_checked_s048_eq]
  decide +kernel
theorem se048 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail048 = s048 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t048 :: tail047) = s048
  rw [split_cons, se047]
  exact sr048

def s049 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t049 : ℚ × ℚ := ((0 / 1 : ℚ), (151 / 32 : ℚ))
def tail049 : List (ℚ × ℚ) := t049 :: tail048



private def root120_checked_s049 : Split := ⟨root120_checked_s049_q000, root120_checked_s049_q001, ⟨[], root120_checked_s049_q002⟩, true⟩
private theorem root120_checked_s049_eq : root120_checked_s049 = s049 := by
  simp only [root120_checked_s049, s049, root120_checked_s049_q000_eq, root120_checked_s049_q001_eq, root120_checked_s049_q002_eq]

theorem sr049 : splitStep t049 s048 = s049 := by
  rw [← root120_checked_s049_eq]
  decide +kernel
theorem se049 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail049 = s049 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t049 :: tail048) = s049
  rw [split_cons, se048]
  exact sr049

def s050 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t050 : ℚ × ℚ := ((0 / 1 : ℚ), (19 / 4 : ℚ))
def tail050 : List (ℚ × ℚ) := t050 :: tail049



private def root120_checked_s050 : Split := ⟨root120_checked_s050_q000, root120_checked_s050_q001, ⟨[], root120_checked_s050_q002⟩, true⟩
private theorem root120_checked_s050_eq : root120_checked_s050 = s050 := by
  simp only [root120_checked_s050, s050, root120_checked_s050_q000_eq, root120_checked_s050_q001_eq, root120_checked_s050_q002_eq]

theorem sr050 : splitStep t050 s049 = s050 := by
  rw [← root120_checked_s050_eq]
  decide +kernel
theorem se050 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail050 = s050 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t050 :: tail049) = s050
  rw [split_cons, se049]
  exact sr050

def s051 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t051 : ℚ × ℚ := ((0 / 1 : ℚ), (75 / 16 : ℚ))
def tail051 : List (ℚ × ℚ) := t051 :: tail050



private def root120_checked_s051 : Split := ⟨root120_checked_s051_q000, root120_checked_s051_q001, ⟨[], root120_checked_s051_q002⟩, true⟩
private theorem root120_checked_s051_eq : root120_checked_s051 = s051 := by
  simp only [root120_checked_s051, s051, root120_checked_s051_q000_eq, root120_checked_s051_q001_eq, root120_checked_s051_q002_eq]

theorem sr051 : splitStep t051 s050 = s051 := by
  rw [← root120_checked_s051_eq]
  decide +kernel
theorem se051 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail051 = s051 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t051 :: tail050) = s051
  rw [split_cons, se050]
  exact sr051

def s052 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t052 : ℚ × ℚ := ((0 / 1 : ℚ), (151 / 32 : ℚ))
def tail052 : List (ℚ × ℚ) := t052 :: tail051



private def root120_checked_s052 : Split := ⟨root120_checked_s052_q000, root120_checked_s052_q001, ⟨[], root120_checked_s052_q002⟩, true⟩
private theorem root120_checked_s052_eq : root120_checked_s052 = s052 := by
  simp only [root120_checked_s052, s052, root120_checked_s052_q000_eq, root120_checked_s052_q001_eq, root120_checked_s052_q002_eq]

theorem sr052 : splitStep t052 s051 = s052 := by
  rw [← root120_checked_s052_eq]
  decide +kernel
theorem se052 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail052 = s052 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t052 :: tail051) = s052
  rw [split_cons, se051]
  exact sr052

def s053 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t053 : ℚ × ℚ := ((0 / 1 : ℚ), (149 / 32 : ℚ))
def tail053 : List (ℚ × ℚ) := t053 :: tail052



private def root120_checked_s053 : Split := ⟨root120_checked_s053_q000, root120_checked_s053_q001, ⟨[], root120_checked_s053_q002⟩, true⟩
private theorem root120_checked_s053_eq : root120_checked_s053 = s053 := by
  simp only [root120_checked_s053, s053, root120_checked_s053_q000_eq, root120_checked_s053_q001_eq, root120_checked_s053_q002_eq]

theorem sr053 : splitStep t053 s052 = s053 := by
  rw [← root120_checked_s053_eq]
  decide +kernel
theorem se053 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail053 = s053 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t053 :: tail052) = s053
  rw [split_cons, se052]
  exact sr053

def s054 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t054 : ℚ × ℚ := ((0 / 1 : ℚ), (75 / 16 : ℚ))
def tail054 : List (ℚ × ℚ) := t054 :: tail053



private def root120_checked_s054 : Split := ⟨root120_checked_s054_q000, root120_checked_s054_q001, ⟨[], root120_checked_s054_q002⟩, true⟩
private theorem root120_checked_s054_eq : root120_checked_s054 = s054 := by
  simp only [root120_checked_s054, s054, root120_checked_s054_q000_eq, root120_checked_s054_q001_eq, root120_checked_s054_q002_eq]

theorem sr054 : splitStep t054 s053 = s054 := by
  rw [← root120_checked_s054_eq]
  decide +kernel
theorem se054 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail054 = s054 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t054 :: tail053) = s054
  rw [split_cons, se053]
  exact sr054

def s055 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t055 : ℚ × ℚ := ((0 / 1 : ℚ), (37 / 8 : ℚ))
def tail055 : List (ℚ × ℚ) := t055 :: tail054



private def root120_checked_s055 : Split := ⟨root120_checked_s055_q000, root120_checked_s055_q001, ⟨[], root120_checked_s055_q002⟩, true⟩
private theorem root120_checked_s055_eq : root120_checked_s055 = s055 := by
  simp only [root120_checked_s055, s055, root120_checked_s055_q000_eq, root120_checked_s055_q001_eq, root120_checked_s055_q002_eq]

theorem sr055 : splitStep t055 s054 = s055 := by
  rw [← root120_checked_s055_eq]
  decide +kernel
theorem se055 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail055 = s055 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t055 :: tail054) = s055
  rw [split_cons, se054]
  exact sr055

def s056 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t056 : ℚ × ℚ := ((0 / 1 : ℚ), (149 / 32 : ℚ))
def tail056 : List (ℚ × ℚ) := t056 :: tail055



private def root120_checked_s056 : Split := ⟨root120_checked_s056_q000, root120_checked_s056_q001, ⟨[], root120_checked_s056_q002⟩, true⟩
private theorem root120_checked_s056_eq : root120_checked_s056 = s056 := by
  simp only [root120_checked_s056, s056, root120_checked_s056_q000_eq, root120_checked_s056_q001_eq, root120_checked_s056_q002_eq]

theorem sr056 : splitStep t056 s055 = s056 := by
  rw [← root120_checked_s056_eq]
  decide +kernel
theorem se056 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail056 = s056 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t056 :: tail055) = s056
  rw [split_cons, se055]
  exact sr056

def s057 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t057 : ℚ × ℚ := ((0 / 1 : ℚ), (147 / 32 : ℚ))
def tail057 : List (ℚ × ℚ) := t057 :: tail056



private def root120_checked_s057 : Split := ⟨root120_checked_s057_q000, root120_checked_s057_q001, ⟨[], root120_checked_s057_q002⟩, true⟩
private theorem root120_checked_s057_eq : root120_checked_s057 = s057 := by
  simp only [root120_checked_s057, s057, root120_checked_s057_q000_eq, root120_checked_s057_q001_eq, root120_checked_s057_q002_eq]

theorem sr057 : splitStep t057 s056 = s057 := by
  rw [← root120_checked_s057_eq]
  decide +kernel
theorem se057 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail057 = s057 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t057 :: tail056) = s057
  rw [split_cons, se056]
  exact sr057

def s058 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t058 : ℚ × ℚ := ((0 / 1 : ℚ), (37 / 8 : ℚ))
def tail058 : List (ℚ × ℚ) := t058 :: tail057



private def root120_checked_s058 : Split := ⟨root120_checked_s058_q000, root120_checked_s058_q001, ⟨[], root120_checked_s058_q002⟩, true⟩
private theorem root120_checked_s058_eq : root120_checked_s058 = s058 := by
  simp only [root120_checked_s058, s058, root120_checked_s058_q000_eq, root120_checked_s058_q001_eq, root120_checked_s058_q002_eq]

theorem sr058 : splitStep t058 s057 = s058 := by
  rw [← root120_checked_s058_eq]
  decide +kernel
theorem se058 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail058 = s058 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t058 :: tail057) = s058
  rw [split_cons, se057]
  exact sr058

def s059 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t059 : ℚ × ℚ := ((0 / 1 : ℚ), (73 / 16 : ℚ))
def tail059 : List (ℚ × ℚ) := t059 :: tail058



private def root120_checked_s059 : Split := ⟨root120_checked_s059_q000, root120_checked_s059_q001, ⟨[], root120_checked_s059_q002⟩, true⟩
private theorem root120_checked_s059_eq : root120_checked_s059 = s059 := by
  simp only [root120_checked_s059, s059, root120_checked_s059_q000_eq, root120_checked_s059_q001_eq, root120_checked_s059_q002_eq]

theorem sr059 : splitStep t059 s058 = s059 := by
  rw [← root120_checked_s059_eq]
  decide +kernel
theorem se059 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail059 = s059 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t059 :: tail058) = s059
  rw [split_cons, se058]
  exact sr059

def s060 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t060 : ℚ × ℚ := ((0 / 1 : ℚ), (147 / 32 : ℚ))
def tail060 : List (ℚ × ℚ) := t060 :: tail059



private def root120_checked_s060 : Split := ⟨root120_checked_s060_q000, root120_checked_s060_q001, ⟨[], root120_checked_s060_q002⟩, true⟩
private theorem root120_checked_s060_eq : root120_checked_s060 = s060 := by
  simp only [root120_checked_s060, s060, root120_checked_s060_q000_eq, root120_checked_s060_q001_eq, root120_checked_s060_q002_eq]

theorem sr060 : splitStep t060 s059 = s060 := by
  rw [← root120_checked_s060_eq]
  decide +kernel
theorem se060 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail060 = s060 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t060 :: tail059) = s060
  rw [split_cons, se059]
  exact sr060

def s061 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t061 : ℚ × ℚ := ((0 / 1 : ℚ), (145 / 32 : ℚ))
def tail061 : List (ℚ × ℚ) := t061 :: tail060



private def root120_checked_s061 : Split := ⟨root120_checked_s061_q000, root120_checked_s061_q001, ⟨[], root120_checked_s061_q002⟩, true⟩
private theorem root120_checked_s061_eq : root120_checked_s061 = s061 := by
  simp only [root120_checked_s061, s061, root120_checked_s061_q000_eq, root120_checked_s061_q001_eq, root120_checked_s061_q002_eq]

theorem sr061 : splitStep t061 s060 = s061 := by
  rw [← root120_checked_s061_eq]
  decide +kernel
theorem se061 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail061 = s061 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t061 :: tail060) = s061
  rw [split_cons, se060]
  exact sr061

def s062 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t062 : ℚ × ℚ := ((0 / 1 : ℚ), (73 / 16 : ℚ))
def tail062 : List (ℚ × ℚ) := t062 :: tail061



private def root120_checked_s062 : Split := ⟨root120_checked_s062_q000, root120_checked_s062_q001, ⟨[], root120_checked_s062_q002⟩, true⟩
private theorem root120_checked_s062_eq : root120_checked_s062 = s062 := by
  simp only [root120_checked_s062, s062, root120_checked_s062_q000_eq, root120_checked_s062_q001_eq, root120_checked_s062_q002_eq]

theorem sr062 : splitStep t062 s061 = s062 := by
  rw [← root120_checked_s062_eq]
  decide +kernel
theorem se062 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail062 = s062 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t062 :: tail061) = s062
  rw [split_cons, se061]
  exact sr062

def s063 : Split := ⟨(0 / 1 : ℚ), (0 / 1 : ℚ), ⟨[], (0 / 1 : ℚ)⟩, true⟩
def t063 : ℚ × ℚ := ((0 / 1 : ℚ), (9 / 2 : ℚ))
def tail063 : List (ℚ × ℚ) := t063 :: tail062



private def root120_checked_s063 : Split := ⟨root120_checked_s063_q000, root120_checked_s063_q001, ⟨[], root120_checked_s063_q002⟩, true⟩
private theorem root120_checked_s063_eq : root120_checked_s063 = s063 := by
  simp only [root120_checked_s063, s063, root120_checked_s063_q000_eq, root120_checked_s063_q001_eq, root120_checked_s063_q002_eq]

theorem sr063 : splitStep t063 s062 = s063 := by
  rw [← root120_checked_s063_eq]
  decide +kernel
theorem se063 : splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree tail063 = s063 := by
  change splitAll (chunkX0 26) chunkRho (chunkSL 26) (chunkSR 26) seriesDegree (t063 :: tail062) = s063
  rw [split_cons, se062]
  exact sr063


end Li2Lean.P0.CA.Pinned.ModelState26

end
