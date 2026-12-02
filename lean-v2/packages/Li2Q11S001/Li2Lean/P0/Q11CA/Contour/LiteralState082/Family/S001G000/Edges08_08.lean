/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G000082P08U : Rat := ((1443810067261668215191 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082P08LogArgument : Rat := ((2092499037494659636787471510435243483166481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082P08AtanArgument : Rat := ((1443810067261668215191 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082P08U_exact : q11EdgeS001G000082X - pinnedEdge 8 = q11EdgeS001G000082P08U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (40 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (1443810067261668215191 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 8) = N3.frac (1443810067261668215191) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P08U = N3.frac (1443810067261668215191) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1443810067261668215191 : Int) * 1251206922395609045000 = (1443810067261668215191 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 8) = q11EdgeS001G000082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P08LogArgument_exact : q11EdgeS001G000082P08U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P08LogArgument := by
  have hBridge1 : q11EdgeS001G000082P08U = N3.frac (1443810067261668215191) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1443810067261668215191 : Int) * (1443810067261668215191 : Int) * (1565518762650691635176125496485812025000000 : Int) = (2084587510326142895681846510435243483166481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082P08U * q11EdgeS001G000082P08U) = N3.frac (2084587510326142895681846510435243483166481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08U ^ 2) = (q11EdgeS001G000082P08U * q11EdgeS001G000082P08U) := pow_two q11EdgeS001G000082P08U
  have hBridge8 : (q11EdgeS001G000082P08U ^ 2) = N3.frac (2084587510326142895681846510435243483166481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2084587510326142895681846510435243483166481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (2092499037494659636787471510435243483166481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P08U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (2092499037494659636787471510435243483166481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P08LogArgument = N3.frac (2092499037494659636787471510435243483166481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2092499037494659636787471510435243483166481 : Int) * 1565518762650691635176125496485812025000000 = (2092499037494659636787471510435243483166481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082P08U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P08AtanArgument_exact : q11EdgeS001G000082P08U / q11EdgeS001G000082Y = q11EdgeS001G000082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P08U = N3.frac (1443810067261668215191) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1443810067261668215191 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (1443810067261668215191 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P08U / q11EdgeS001G000082Y) = N3.frac (1443810067261668215191) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P08AtanArgument = N3.frac (1443810067261668215191) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1443810067261668215191 : Int) * 88946765925000000000 = (1443810067261668215191 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P08U / q11EdgeS001G000082Y) = q11EdgeS001G000082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P08LogK : Int := 1
def q11EdgeS001G000082P08LogDown : Rat := ((734812982675 : Rat) / 1099511627776)
def q11EdgeS001G000082P08LogUp : Rat := ((183703245669 : Rat) / 274877906944)
def q11EdgeS001G000082P08LogY : Rat := ((-364698645101 : Rat) / 1834324610451)
theorem q11EdgeS001G000082P08LogK_exact : logRed q11EdgeS001G000082P08LogArgument = q11EdgeS001G000082P08LogK := by
  have hBridge1 : q11EdgeS001G000082P08LogArgument = N3.frac (2092499037494659636787471510435243483166481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3881663134235033248811676906755616991921 : Int) * 2092499037494659636787471510435243483166481 + (-5188297046349502256584782687124187822451 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P08LogArgument.num = (2092499037494659636787471510435243483166481 : Int) ∧ q11EdgeS001G000082P08LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (3881663134235033248811676906755616991921) (-5188297046349502256584782687124187822451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2092499037494659636787471510435243483166481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2092499037494659636787471510435243483166481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2092499037494659636787471510435243483166481 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2092499037494659636787471510435243483166481 : Int) * 1 * (1565518762650691635176125496485812025000000 : Int) = (2092499037494659636787471510435243483166481 : Int) * 1565518762650691635176125496485812025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P08LogArgument / pow2z (0 : Int)) = N3.frac (2092499037494659636787471510435243483166481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt41 : (4 : Int) * 1565518762650691635176125496485812025000000 < (2092499037494659636787471510435243483166481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15422061881212369657912545362482349499442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2092499037494659636787471510435243483166481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G000082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G000082P08LogDown_exact : rdn (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK) = q11EdgeS001G000082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogArgument = N3.frac (2092499037494659636787471510435243483166481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131037525301383270352250992971624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092499037494659636787471510435243483166481 : Int) * 1 * (3131037525301383270352250992971624050000000 : Int) = (2092499037494659636787471510435243483166481 : Int) * 1565518762650691635176125496485812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK) = N3.frac (2092499037494659636787471510435243483166481) (3131037525301383270352250992971624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131037525301383270352250992971624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734812982675 : Int) * 3131037525301383270352250992971624050000000 ≤ (2092499037494659636787471510435243483166481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1406254960394281756170402596010245361776256 rfl
  have hInt18 : (2092499037494659636787471510435243483166481 : Int) * 1099511627776 < ((734812982675 : Int)+1) * 3131037525301383270352250992971624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1724782564907101514181848396961378688223743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK)) = N3.frac (734812982675) 1099511627776 := root129_rdn_cert (734812982675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P08LogDown = N3.frac (734812982675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734812982675 : Int) * 1099511627776 = (734812982675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK)) = q11EdgeS001G000082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P08LogUp_exact : rup (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK) = q11EdgeS001G000082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogArgument = N3.frac (2092499037494659636787471510435243483166481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131037525301383270352250992971624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092499037494659636787471510435243483166481 : Int) * 1 * (3131037525301383270352250992971624050000000 : Int) = (2092499037494659636787471510435243483166481 : Int) * 1565518762650691635176125496485812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK) = N3.frac (2092499037494659636787471510435243483166481) (3131037525301383270352250992971624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131037525301383270352250992971624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734812982676 : Int)-1) * 3131037525301383270352250992971624050000000 < (2092499037494659636787471510435243483166481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1406254960394281756170402596010245361776255 rfl
  have hInt18 : (2092499037494659636787471510435243483166481 : Int) * 1099511627776 ≤ (734812982676 : Int) * 3131037525301383270352250992971624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1724782564907101514181848396961378688223744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK)) = N3.frac (734812982676) 1099511627776 := root129_rup_cert (734812982676 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P08LogUp = N3.frac (183703245669) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734812982676 : Int) * 274877906944 = (183703245669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P08LogArgument / pow2z q11EdgeS001G000082P08LogK)) = q11EdgeS001G000082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P08LogY_exact : logCoordinate q11EdgeS001G000082P08LogDown = q11EdgeS001G000082P08LogY := by
  have hBridge1 : q11EdgeS001G000082P08LogDown = N3.frac (734812982675) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734812982675 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364698645101 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P08LogDown - (1 : Rat)) = N3.frac (-364698645101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734812982675 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834324610451 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P08LogDown + (1 : Rat)) = N3.frac (1834324610451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364698645101 : Int) * 1099511627776 * (1834324610451 : Int) = (-364698645101 : Int) * 1099511627776 * (1834324610451 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P08LogDown - (1 : Rat)) / (q11EdgeS001G000082P08LogDown + (1 : Rat))) = N3.frac (-364698645101) (1834324610451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P08LogDown = ((q11EdgeS001G000082P08LogDown - (1 : Rat)) / (q11EdgeS001G000082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P08LogDown = N3.frac (-364698645101) (1834324610451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt23 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364698645101 : Int) * 1834324610451 = (-364698645101 : Int) * 1834324610451 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P08LogDown = q11EdgeS001G000082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P08LogH0 : Rat := ((2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124 : Rat) / 2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895)
def q11EdgeS001G000082P08LogH1 : Rat := ((267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429 : Rat) / 783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895)
def q11EdgeS001G000082P08LogH2 : Rat := ((47915724690201341186137163706631743319787758455689480766124754675748693664 : Rat) / 232796977432008192851360036284514334802706957706791403392008946437011917895)
def q11EdgeS001G000082P08LogH3 : Rat := ((14276601878421487247581765963220249366368206070319 : Rat) / 96861900776743244126050386781491564710513639924853)
def q11EdgeS001G000082P08LogH4 : Rat := ((471719264903887509189620 : Rat) / 4112468282396482431406379)
def q11EdgeS001G000082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P08LogP1 : Rat := ((133005101738505151300201 : Rat) / 3364746776506212898423401)
def q11EdgeS001G000082P08LogP2 : Rat := ((17690357088470106020796889147534770760822640401 : Rat) / 11321520870008950612135759493940572498631464406801)
def q11EdgeS001G000082P08LogP3 : Rat := ((2352907744342452224951997235744096143834736207072480151728923022020601 : Rat) / 38094050852510431557495278664738709331352047624747684191419645780601950201)
def q11EdgeS001G000082P08LogP4 : Rat := ((312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801 : Rat) / 128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601)
def q11EdgeS001G000082P08LogP5 : Rat := ((41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001 : Rat) / 431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001)
def q11EdgeS001G000082P08LogP6 : Rat := ((5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201 : Rat) / 1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401)
theorem q11EdgeS001G000082P08LogH6_exact : hsum (q11EdgeS001G000082P08LogY ^ 2) 6 0 = q11EdgeS001G000082P08LogH6 := by
  have hBridge1 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt2 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge6 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge8 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P08LogH5_exact : hsum (q11EdgeS001G000082P08LogY ^ 2) 5 1 = q11EdgeS001G000082P08LogH5 := by
  have hBridge1 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt2 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge6 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge8 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133005101738505151300201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3364746776506212898423401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH6)) = q11EdgeS001G000082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 5 0 q11EdgeS001G000082P08LogH6 q11EdgeS001G000082P08LogH5 q11EdgeS001G000082P08LogH6_exact hBridge32
theorem q11EdgeS001G000082P08LogH4_exact : hsum (q11EdgeS001G000082P08LogY ^ 2) 4 2 = q11EdgeS001G000082P08LogH4 := by
  have hBridge1 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt2 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge6 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge8 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogH4 = N3.frac (471719264903887509189620) (4112468282396482431406379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37012214541568341882657411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133005101738505151300201 : Int) * (1 : Int) * (37012214541568341882657411 : Int) = (133005101738505151300201 : Int) * 3364746776506212898423401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH5) = N3.frac (133005101738505151300201) (37012214541568341882657411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37012214541568341882657411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4112468282396482431406379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37012214541568341882657411 + (133005101738505151300201 : Int) * 9) * (4112468282396482431406379 : Int) = (471719264903887509189620 : Int) * 9 * 37012214541568341882657411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH5)) = N3.frac (471719264903887509189620) (4112468282396482431406379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4112468282396482431406379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4112468282396482431406379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (471719264903887509189620 : Int) * 4112468282396482431406379 = (471719264903887509189620 : Int) * 4112468282396482431406379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH5)) = q11EdgeS001G000082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 4 1 q11EdgeS001G000082P08LogH5 q11EdgeS001G000082P08LogH4 q11EdgeS001G000082P08LogH5_exact hBridge32
theorem q11EdgeS001G000082P08LogH3_exact : hsum (q11EdgeS001G000082P08LogY ^ 2) 3 3 = q11EdgeS001G000082P08LogH3 := by
  have hBridge1 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt2 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge6 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge8 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogH3 = N3.frac (14276601878421487247581765963220249366368206070319) (96861900776743244126050386781491564710513639924853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P08LogH4 = N3.frac (471719264903887509189620) (4112468282396482431406379) := rfl
  have hInt19 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4112468282396482431406379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13837414396677606303721483825927366387216234274979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133005101738505151300201 : Int) * (471719264903887509189620 : Int) * (13837414396677606303721483825927366387216234274979 : Int) = (62741068820554420551468876756126139878853113620 : Int) * 3364746776506212898423401 * 4112468282396482431406379 := rfl
  have hBridge23 : ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH4) = N3.frac (62741068820554420551468876756126139878853113620) (13837414396677606303721483825927366387216234274979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13837414396677606303721483825927366387216234274979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96861900776743244126050386781491564710513639924853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13837414396677606303721483825927366387216234274979 + (62741068820554420551468876756126139878853113620 : Int) * 7) * (96861900776743244126050386781491564710513639924853 : Int) = (14276601878421487247581765963220249366368206070319 : Int) * 7 * 13837414396677606303721483825927366387216234274979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH4)) = N3.frac (14276601878421487247581765963220249366368206070319) (96861900776743244126050386781491564710513639924853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96861900776743244126050386781491564710513639924853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96861900776743244126050386781491564710513639924853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14276601878421487247581765963220249366368206070319 : Int) * 96861900776743244126050386781491564710513639924853 = (14276601878421487247581765963220249366368206070319 : Int) * 96861900776743244126050386781491564710513639924853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH4)) = q11EdgeS001G000082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 3 2 q11EdgeS001G000082P08LogH4 q11EdgeS001G000082P08LogH3 q11EdgeS001G000082P08LogH4_exact hBridge32
theorem q11EdgeS001G000082P08LogH2_exact : hsum (q11EdgeS001G000082P08LogY ^ 2) 2 4 = q11EdgeS001G000082P08LogH2 := by
  have hBridge1 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt2 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge6 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge8 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogH2 = N3.frac (47915724690201341186137163706631743319787758455689480766124754675748693664) (232796977432008192851360036284514334802706957706791403392008946437011917895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P08LogH3 = N3.frac (14276601878421487247581765963220249366368206070319) (96861900776743244126050386781491564710513639924853) := rfl
  have hInt19 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96861900776743244126050386781491564710513639924853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46559395486401638570272007256902866960541391541358280678401789287402383579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133005101738505151300201 : Int) * (14276601878421487247581765963220249366368206070319 : Int) * (46559395486401638570272007256902866960541391541358280678401789287402383579 : Int) = (271265840759940523173031289945775271849273382866240017544593077669262017 : Int) * 3364746776506212898423401 * 96861900776743244126050386781491564710513639924853 := rfl
  have hBridge23 : ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH3) = N3.frac (271265840759940523173031289945775271849273382866240017544593077669262017) (46559395486401638570272007256902866960541391541358280678401789287402383579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46559395486401638570272007256902866960541391541358280678401789287402383579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232796977432008192851360036284514334802706957706791403392008946437011917895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46559395486401638570272007256902866960541391541358280678401789287402383579 + (271265840759940523173031289945775271849273382866240017544593077669262017 : Int) * 5) * (232796977432008192851360036284514334802706957706791403392008946437011917895 : Int) = (47915724690201341186137163706631743319787758455689480766124754675748693664 : Int) * 5 * 46559395486401638570272007256902866960541391541358280678401789287402383579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH3)) = N3.frac (47915724690201341186137163706631743319787758455689480766124754675748693664) (232796977432008192851360036284514334802706957706791403392008946437011917895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232796977432008192851360036284514334802706957706791403392008946437011917895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232796977432008192851360036284514334802706957706791403392008946437011917895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47915724690201341186137163706631743319787758455689480766124754675748693664 : Int) * 232796977432008192851360036284514334802706957706791403392008946437011917895 = (47915724690201341186137163706631743319787758455689480766124754675748693664 : Int) * 232796977432008192851360036284514334802706957706791403392008946437011917895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH3)) = q11EdgeS001G000082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 2 3 q11EdgeS001G000082P08LogH3 q11EdgeS001G000082P08LogH2 q11EdgeS001G000082P08LogH3_exact hBridge32
theorem q11EdgeS001G000082P08LogH1_exact : hsum (q11EdgeS001G000082P08LogY ^ 2) 1 5 = q11EdgeS001G000082P08LogH1 := by
  have hBridge1 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt2 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge6 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge8 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogH1 = N3.frac (267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429) (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P08LogH2 = N3.frac (47915724690201341186137163706631743319787758455689480766124754675748693664) (232796977432008192851360036284514334802706957706791403392008946437011917895) := rfl
  have hInt19 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232796977432008192851360036284514334802706957706791403392008946437011917895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133005101738505151300201 : Int) * (47915724690201341186137163706631743319787758455689480766124754675748693664 : Int) * (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) = (6373035837294432606793551419447967405351804095630239236550072052703172703521542594799496850626464 : Int) * 3364746776506212898423401 * 232796977432008192851360036284514334802706957706791403392008946437011917895 := rfl
  have hBridge23 : ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH2) = N3.frac (6373035837294432606793551419447967405351804095630239236550072052703172703521542594799496850626464) (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 + (6373035837294432606793551419447967405351804095630239236550072052703172703521542594799496850626464 : Int) * 3) * (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) = (267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429 : Int) * 3 * 783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH2)) = N3.frac (267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429) (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429 : Int) * 783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 = (267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429 : Int) * 783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH2)) = q11EdgeS001G000082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 1 4 q11EdgeS001G000082P08LogH2 q11EdgeS001G000082P08LogH1 q11EdgeS001G000082P08LogH2_exact hBridge32
theorem q11EdgeS001G000082P08LogH0_exact : hsum (q11EdgeS001G000082P08LogY ^ 2) 0 6 = q11EdgeS001G000082P08LogH0 := by
  have hBridge1 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt2 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge6 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge8 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P08LogH0 = N3.frac (2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124) (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P08LogH1 = N3.frac (267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429) (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895) := rfl
  have hInt19 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133005101738505151300201 : Int) * (267473995635540818870881507288875359013225362989835215584249007345923707242243047217647261103513429 : Int) * (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) = (35575406001909589419238675206678089711301296738093574165107147776269212565257600867397080947443500522772865944708613899229 : Int) * 3364746776506212898423401 * 783302879394739158792263867608282174823620676682614929043096805879661603616164513868543292758660895 := rfl
  have hBridge23 : ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH1) = N3.frac (35575406001909589419238675206678089711301296738093574165107147776269212565257600867397080947443500522772865944708613899229) (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 + (35575406001909589419238675206678089711301296738093574165107147776269212565257600867397080947443500522772865944708613899229 : Int) * 1) * (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) = (2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124 : Int) * 1 * 2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH1)) = N3.frac (2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124) (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124 : Int) * 2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 = (2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124 : Int) * 2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P08LogY ^ 2) * q11EdgeS001G000082P08LogH1)) = q11EdgeS001G000082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 0 5 q11EdgeS001G000082P08LogH1 q11EdgeS001G000082P08LogH0 q11EdgeS001G000082P08LogH1_exact hBridge32
theorem q11EdgeS001G000082P08LogP0_exact : (q11EdgeS001G000082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P08LogP0 := by
  have hBridge1 : q11EdgeS001G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P08LogP1_exact : (q11EdgeS001G000082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P08LogP1 := by
  have hBridge1 : q11EdgeS001G000082P08LogP1 = N3.frac (133005101738505151300201) (3364746776506212898423401) := rfl
  have hBridge2 : q11EdgeS001G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt4 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge8 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge10 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133005101738505151300201 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1 * 3364746776506212898423401 := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogP0 * (q11EdgeS001G000082P08LogY ^ 2)) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133005101738505151300201 : Int) * 3364746776506212898423401 = (133005101738505151300201 : Int) * 3364746776506212898423401 := rfl
  have hBridge19 : (q11EdgeS001G000082P08LogP0 * (q11EdgeS001G000082P08LogY ^ 2)) = q11EdgeS001G000082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 0 q11EdgeS001G000082P08LogP0 q11EdgeS001G000082P08LogP1 q11EdgeS001G000082P08LogP0_exact hBridge19
theorem q11EdgeS001G000082P08LogP2_exact : (q11EdgeS001G000082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P08LogP2 := by
  have hBridge1 : q11EdgeS001G000082P08LogP2 = N3.frac (17690357088470106020796889147534770760822640401) (11321520870008950612135759493940572498631464406801) := rfl
  have hBridge2 : q11EdgeS001G000082P08LogP1 = N3.frac (133005101738505151300201) (3364746776506212898423401) := rfl
  have hBridge3 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt4 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge8 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge10 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge9.trans hBridge8
  have hInt11 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11321520870008950612135759493940572498631464406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133005101738505151300201 : Int) * (133005101738505151300201 : Int) * (11321520870008950612135759493940572498631464406801 : Int) = (17690357088470106020796889147534770760822640401 : Int) * 3364746776506212898423401 * 3364746776506212898423401 := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogP1 * (q11EdgeS001G000082P08LogY ^ 2)) = N3.frac (17690357088470106020796889147534770760822640401) (11321520870008950612135759493940572498631464406801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11321520870008950612135759493940572498631464406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11321520870008950612135759493940572498631464406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17690357088470106020796889147534770760822640401 : Int) * 11321520870008950612135759493940572498631464406801 = (17690357088470106020796889147534770760822640401 : Int) * 11321520870008950612135759493940572498631464406801 := rfl
  have hBridge19 : (q11EdgeS001G000082P08LogP1 * (q11EdgeS001G000082P08LogY ^ 2)) = q11EdgeS001G000082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 1 q11EdgeS001G000082P08LogP1 q11EdgeS001G000082P08LogP2 q11EdgeS001G000082P08LogP1_exact hBridge19
theorem q11EdgeS001G000082P08LogP3_exact : (q11EdgeS001G000082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P08LogP3 := by
  have hBridge1 : q11EdgeS001G000082P08LogP3 = N3.frac (2352907744342452224951997235744096143834736207072480151728923022020601) (38094050852510431557495278664738709331352047624747684191419645780601950201) := rfl
  have hBridge2 : q11EdgeS001G000082P08LogP2 = N3.frac (17690357088470106020796889147534770760822640401) (11321520870008950612135759493940572498631464406801) := rfl
  have hBridge3 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt4 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge8 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge10 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge9.trans hBridge8
  have hInt11 : (11321520870008950612135759493940572498631464406801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38094050852510431557495278664738709331352047624747684191419645780601950201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17690357088470106020796889147534770760822640401 : Int) * (133005101738505151300201 : Int) * (38094050852510431557495278664738709331352047624747684191419645780601950201 : Int) = (2352907744342452224951997235744096143834736207072480151728923022020601 : Int) * 11321520870008950612135759493940572498631464406801 * 3364746776506212898423401 := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogP2 * (q11EdgeS001G000082P08LogY ^ 2)) = N3.frac (2352907744342452224951997235744096143834736207072480151728923022020601) (38094050852510431557495278664738709331352047624747684191419645780601950201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38094050852510431557495278664738709331352047624747684191419645780601950201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38094050852510431557495278664738709331352047624747684191419645780601950201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2352907744342452224951997235744096143834736207072480151728923022020601 : Int) * 38094050852510431557495278664738709331352047624747684191419645780601950201 = (2352907744342452224951997235744096143834736207072480151728923022020601 : Int) * 38094050852510431557495278664738709331352047624747684191419645780601950201 := rfl
  have hBridge19 : (q11EdgeS001G000082P08LogP2 * (q11EdgeS001G000082P08LogY ^ 2)) = q11EdgeS001G000082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 2 q11EdgeS001G000082P08LogP2 q11EdgeS001G000082P08LogP3 q11EdgeS001G000082P08LogP2_exact hBridge19
theorem q11EdgeS001G000082P08LogP4_exact : (q11EdgeS001G000082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P08LogP4 := by
  have hBridge1 : q11EdgeS001G000082P08LogP4 = N3.frac (312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801) (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601) := rfl
  have hBridge2 : q11EdgeS001G000082P08LogP3 = N3.frac (2352907744342452224951997235744096143834736207072480151728923022020601) (38094050852510431557495278664738709331352047624747684191419645780601950201) := rfl
  have hBridge3 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt4 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge8 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge10 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge9.trans hBridge8
  have hInt11 : (38094050852510431557495278664738709331352047624747684191419645780601950201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2352907744342452224951997235744096143834736207072480151728923022020601 : Int) * (133005101738505151300201 : Int) * (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 : Int) = (312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801 : Int) * 38094050852510431557495278664738709331352047624747684191419645780601950201 * 3364746776506212898423401 := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogP3 * (q11EdgeS001G000082P08LogY ^ 2)) = N3.frac (312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801) (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801 : Int) * 128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 = (312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801 : Int) * 128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 := rfl
  have hBridge19 : (q11EdgeS001G000082P08LogP3 * (q11EdgeS001G000082P08LogY ^ 2)) = q11EdgeS001G000082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 3 q11EdgeS001G000082P08LogP3 q11EdgeS001G000082P08LogP4 q11EdgeS001G000082P08LogP3_exact hBridge19
theorem q11EdgeS001G000082P08LogP5_exact : (q11EdgeS001G000082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P08LogP5 := by
  have hBridge1 : q11EdgeS001G000082P08LogP5 = N3.frac (41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001) (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001) := rfl
  have hBridge2 : q11EdgeS001G000082P08LogP4 = N3.frac (312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801) (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601) := rfl
  have hBridge3 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt4 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge8 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge10 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge9.trans hBridge8
  have hInt11 : (128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312948733917584526498452446349673504482040458758835125025761597661512081559575686749357440801 : Int) * (133005101738505151300201 : Int) * (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 : Int) = (41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001 : Int) * 128176834810048225984188632881355264971137928911700624752506750053035535137190556814852538815053601 * 3364746776506212898423401 := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogP4 * (q11EdgeS001G000082P08LogY ^ 2)) = N3.frac (41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001) (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001 : Int) * 431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 = (41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001 : Int) * 431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 := rfl
  have hBridge19 : (q11EdgeS001G000082P08LogP4 * (q11EdgeS001G000082P08LogY ^ 2)) = q11EdgeS001G000082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 4 q11EdgeS001G000082P08LogP4 q11EdgeS001G000082P08LogP5 q11EdgeS001G000082P08LogP4_exact hBridge19
theorem q11EdgeS001G000082P08LogP6_exact : (q11EdgeS001G000082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P08LogP6 := by
  have hBridge1 : q11EdgeS001G000082P08LogP6 = N3.frac (5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201) (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401) := rfl
  have hBridge2 : q11EdgeS001G000082P08LogP5 = N3.frac (41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001) (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001) := rfl
  have hBridge3 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hInt4 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge8 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge10 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge9.trans hBridge8
  have hInt11 : (431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41623778193644707713975949138231323377804696978132001949214883250005789159426485793304994533867622610559919036901001 : Int) * (133005101738505151300201 : Int) * (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 : Int) = (5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201 : Int) * 431282591749879107844750121494011977281722469556158183709337614762709076796041526158403266849468236294131525174378207717001 * 3364746776506212898423401 := rfl
  have hBridge15 : (q11EdgeS001G000082P08LogP5 * (q11EdgeS001G000082P08LogY ^ 2)) = N3.frac (5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201) (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201 : Int) * 1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 = (5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201 : Int) * 1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 := rfl
  have hBridge19 : (q11EdgeS001G000082P08LogP5 * (q11EdgeS001G000082P08LogY ^ 2)) = q11EdgeS001G000082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08LogY ^ 2) 5 q11EdgeS001G000082P08LogP5 q11EdgeS001G000082P08LogP6 q11EdgeS001G000082P08LogP5_exact hBridge19
def q11EdgeS001G000082P08LogPositive : QI := ⟨((319014299457 : Rat) / 1099511627776), ((79753575733 : Rat) / 274877906944)⟩
theorem q11EdgeS001G000082P08LogPositive_exact : logPos q11EdgeS001G000082P08LogArgument q11EdgeS001G000082P08LogK = q11EdgeS001G000082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P08LogArgument q11EdgeS001G000082P08LogK q11EdgeS001G000082P08LogDown q11EdgeS001G000082P08LogUp q11EdgeS001G000082P08LogY q11EdgeS001G000082P08LogH0 q11EdgeS001G000082P08LogP6 q11EdgeS001G000082P08LogPositive
    q11EdgeS001G000082P08LogDown_exact q11EdgeS001G000082P08LogUp_exact q11EdgeS001G000082P08LogY_exact q11EdgeS001G000082P08LogH0_exact q11EdgeS001G000082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P08LogDown = N3.frac (734812982675) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P08LogUp = N3.frac (183703245669) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G000082P08LogY = N3.frac (-364698645101) (1834324610451) := rfl
  have hBridge7 : q11EdgeS001G000082P08LogH0 = N3.frac (2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124) (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895) := rfl
  have hBridge8 : q11EdgeS001G000082P08LogP6 = N3.frac (5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201) (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734812982675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734812982674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834324610451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834324610450 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364698645101 : Int) * 1 < (0 : Int) * 1834324610451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364698645100 rfl
  have hBridge16 : q11EdgeS001G000082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082P08LogY) = N3.frac (364698645101) (1834324610451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364698645101) (1834324610451))
  have hInt18 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364698645101 : Int) * (2671191244473393026248267195447862395321827499581282474611059237992824681874400260724305933916416055653576630899242105503124 : Int) * (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 : Int) = (-974179827665100490917005175428860570460558929948536363310609736046432664239425128143115518997931378078662008313629967124759818722795524 : Int) * 1834324610451 * 2635615838471483436829028520241184305610526202843188900445952090216555469309142659856908852968972555130803764954533491603895 := rfl
  have hBridge22 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0) = N3.frac (-974179827665100490917005175428860570460558929948536363310609736046432664239425128143115518997931378078662008313629967124759818722795524) (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-974179827665100490917005175428860570460558929948536363310609736046432664239425128143115518997931378078662008313629967124759818722795524 : Int) * (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 : Int) = (-1948359655330200981834010350857721140921117859897072726621219472092865328478850256286231037995862756157324016627259934249519637445591048 : Int) * 1 * 4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) = N3.frac (-1948359655330200981834010350857721140921117859897072726621219472092865328478850256286231037995862756157324016627259934249519637445591048) (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2661892467422815027179561156579628907237281803588826454721362982566337090905236494965017624752541824831165099998037333453401356578960204527261916596949825730851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364698645101 : Int) * (5536174853386686520196442174872328156369712131152511010272488052339665040883378085605003797414561304871441612139001743213147570352868401201 : Int) * (2661892467422815027179561156579628907237281803588826454721362982566337090905236494965017624752541824831165099998037333453401356578960204527261916596949825730851 : Int) = (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301 : Int) * 1834324610451 * 1451156710353650737319641954783821161091971862023018458520807643622822485945572934227581579149124828366615984291184712687290964905601947604483940401 := rfl
  have hBridge32 : ((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) = N3.frac (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301) (2661892467422815027179561156579628907237281803588826454721362982566337090905236494965017624752541824831165099998037333453401356578960204527261916596949825730851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834324610451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364698645101 : Int) * (-364698645101 : Int) * (3364746776506212898423401 : Int) = (133005101738505151300201 : Int) * 1834324610451 * 1834324610451 := rfl
  have hBridge37 : (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) = N3.frac (133005101738505151300201) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082P08LogY ^ 2) = (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogY) := pow_two q11EdgeS001G000082P08LogY
  have hBridge39 : (q11EdgeS001G000082P08LogY ^ 2) = N3.frac (133005101738505151300201) (3364746776506212898423401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3364746776506212898423401 - (133005101738505151300201 : Int) * 1) * (3364746776506212898423401 : Int) = (3231741674767707747123200 : Int) * 1 * 3364746776506212898423401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2)) = N3.frac (3231741674767707747123200) (3364746776506212898423401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2661892467422815027179561156579628907237281803588826454721362982566337090905236494965017624752541824831165099998037333453401356578960204527261916596949825730851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3364746776506212898423401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2556670499184790536901038862134358484801084493519435547519196355564414671278305425321512387591792985070786593262625887917913483699486934204473546196410118963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3231741674767707747123200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301 : Int) * 3364746776506212898423401 * (2556670499184790536901038862134358484801084493519435547519196355564414671278305425321512387591792985070786593262625887917913483699486934204473546196410118963200 : Int) = (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301 : Int) * 2661892467422815027179561156579628907237281803588826454721362982566337090905236494965017624752541824831165099998037333453401356578960204527261916596949825730851 * (3231741674767707747123200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))) = N3.frac (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301) (2556670499184790536901038862134358484801084493519435547519196355564414671278305425321512387591792985070786593262625887917913483699486934204473546196410118963200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2556670499184790536901038862134358484801084493519435547519196355564414671278305425321512387591792985070786593262625887917913483699486934204473546196410118963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301 : Int) * (1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 : Int) = (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301 : Int) * 1 * 2556670499184790536901038862134358484801084493519435547519196355564414671278305425321512387591792985070786593262625887917913483699486934204473546196410118963200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2)))) = N3.frac (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301) (1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G000082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G000082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G000082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183703245669 : Int) * 1099511627776 - (734812982675 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082P08LogUp - q11EdgeS001G000082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734812982675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734812982675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734812982675 : Int) = (1 : Int) * 1099511627776 * (734812982675 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082P08LogUp - q11EdgeS001G000082P08LogDown) / q11EdgeS001G000082P08LogDown) = N3.frac (1) (734812982675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1948359655330200981834010350857721140921117859897072726621219472092865328478850256286231037995862756157324016627259934249519637445591048 : Int) * 1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 - (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301 : Int) * 4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645) * (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) = (-5666935608219381939627044969616816516964242271074759928173580099710443947562077338271474014073039674394031024172593085764419190225581952910151045145639698631551 : Int) * 4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 * 1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) = N3.frac (-5666935608219381939627044969616816516964242271074759928173580099710443947562077338271474014073039674394031024172593085764419190225581952910151045145639698631551) (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5666935608219381939627044969616816516964242271074759928173580099710443947562077338271474014073039674394031024172593085764419190225581952910151045145639698631551 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600) * (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 : Int) = (77817604188911597889926324545029100046559528794370874889224128781408826168017557928257977885278190457867131746697993897072006542540354650266072085721733760106199495585125309 : Int) * 14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) + ((q11EdgeS001G000082P08LogK : Rat) * L2.lo)) = N3.frac (77817604188911597889926324545029100046559528794370874889224128781408826168017557928257977885278190457867131746697993897072006542540354650266072085721733760106199495585125309) (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1948359655330200981834010350857721140921117859897072726621219472092865328478850256286231037995862756157324016627259934249519637445591048 : Int) * 1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 + (2019035468072351895147462933536631786285487277064723979040361085504486213450343759972060076783050394694917346935725090228512041157261182386960781166301 : Int) * 4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645) * (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) = (-5666935563800601642035303276372631979158342972794039832749652560822500066463380642363911294687717985166922340884411453178467205198317047450405032632502512972929 : Int) * 4834574996202689594533506407080179369955923410755460688449128088066292319471526595634810327123323816980021737500748812712747575069306645 * 1278335249592395268450519431067179242400542246759717773759598177782207335639152712660756193795896492535393296631312943958956741849743467102236773098205059481600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) = N3.frac (-5666935563800601642035303276372631979158342972794039832749652560822500066463380642363911294687717985166922340884411453178467205198317047450405032632502512972929) (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734812982675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5666935563800601642035303276372631979158342972794039832749652560822500066463380642363911294687717985166922340884411453178467205198317047450405032632502512972929 : Int) * 734812982675 + (1 : Int) * 14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600) * (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) = (-5666935563781465224910055390654938724138665020876577183498214040011725144133100952069746229309617603427154569955799741625810481605612154635553572253567796835457 : Int) * 14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 * 734812982675 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) + ((q11EdgeS001G000082P08LogUp - q11EdgeS001G000082P08LogDown) / q11EdgeS001G000082P08LogDown)) = N3.frac (-5666935563781465224910055390654938724138665020876577183498214040011725144133100952069746229309617603427154569955799741625810481605612154635553572253567796835457) (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5666935563781465224910055390654938724138665020876577183498214040011725144133100952069746229309617603427154569955799741625810481605612154635553572253567796835457 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600) * (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 : Int) = (77817605036497594798706446666981045175544608825573605379751701878887229239236658234908751228468436101600056634327468642946373968133048754616085762411245630189409572948716611 : Int) * 14061687745516347952955713741738971666405964714356895511355579955604280692030679839268318131754861417889326262944442383548524160347178138124604504080255654297600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) + ((q11EdgeS001G000082P08LogUp - q11EdgeS001G000082P08LogDown) / q11EdgeS001G000082P08LogDown)) + ((q11EdgeS001G000082P08LogK : Rat) * L2.hi)) = N3.frac (77817605036497594798706446666981045175544608825573605379751701878887229239236658234908751228468436101600056634327468642946373968133048754616085762411245630189409572948716611) (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319014299457 : Int) * 268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 ≤ (77817604188911597889926324545029100046559528794370874889224128781408826168017557928257977885278190457867131746697993897072006542540354650266072085721733760106199495585125309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427861059723107482062645063354942376100947647137296152623481909466677963941137346350481984085137423764387023658585968193679674966443860271968444081234019791254071524982784 rfl
  have hInt115 : (77817604188911597889926324545029100046559528794370874889224128781408826168017557928257977885278190457867131746697993897072006542540354650266072085721733760106199495585125309 : Int) * 1099511627776 < ((319014299457 : Int)+1) * 268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267777547904745809467318491673304520865589968688100121285036353059181864288230948210982856405404254244351729746979734640870883319936703610671568392166317980208745928475017215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) + ((q11EdgeS001G000082P08LogK : Rat) * L2.lo))) = N3.frac (319014299457) 1099511627776 := root129_rdn_cert (319014299457 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319014302932 : Int)-1) * 268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 < (77817605036497594798706446666981045175544608825573605379751701878887229239236658234908751228468436101600056634327468642946373968133048754616085762411245630189409572948716611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185496259811241886111443993128199264667204671728147963141662082665581528825928468510669389484019698591400389618342458585635491628554069907172782542149734749200417130740187135 rfl
  have hInt119 : (77817605036497594798706446666981045175544608825573605379751701878887229239236658234908751228468436101600056634327468642946373968133048754616085762411245630189409572948716611 : Int) * 1099511627776 ≤ (319014302932 : Int) * 268205408964468916949381136736659463241690916335237417437659834968648542252172085557333338389489391668116116770638320609064562994903147470943536836247552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82709149153227030837937143608460198574486244607089454295997752303067013426243617046663948905469693076715727152295862023429071366349077563770754294097817250799582869259812864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) + ((q11EdgeS001G000082P08LogUp - q11EdgeS001G000082P08LogDown) / q11EdgeS001G000082P08LogDown)) + ((q11EdgeS001G000082P08LogK : Rat) * L2.hi))) = N3.frac (319014302932) 1099511627776 := root129_rup_cert (319014302932 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082P08LogPositive.lo = N3.frac (319014299457) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G000082P08LogPositive.hi = N3.frac (79753575733) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319014299457 : Int) * 1099511627776 = (319014299457 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) + ((q11EdgeS001G000082P08LogK : Rat) * L2.lo))) = q11EdgeS001G000082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319014302932 : Int) * 274877906944 = (79753575733 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082P08LogY * q11EdgeS001G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P08LogY) * q11EdgeS001G000082P08LogP6) / ((1 : Rat) - (q11EdgeS001G000082P08LogY ^ 2))))) + ((q11EdgeS001G000082P08LogUp - q11EdgeS001G000082P08LogDown) / q11EdgeS001G000082P08LogDown)) + ((q11EdgeS001G000082P08LogK : Rat) * L2.hi))) = q11EdgeS001G000082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082P08LogValue : QI := ⟨((319014299457 : Rat) / 1099511627776), ((79753575733 : Rat) / 274877906944)⟩
theorem q11EdgeS001G000082P08LogValue_exact : logI q11EdgeS001G000082P08LogArgument = q11EdgeS001G000082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P08LogArgument q11EdgeS001G000082P08LogK q11EdgeS001G000082P08LogPositive q11EdgeS001G000082P08LogValue q11EdgeS001G000082P08LogK_exact q11EdgeS001G000082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P08LogArgument = N3.frac (2092499037494659636787471510435243483166481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (2092499037494659636787471510435243483166481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2092499037494659636787471510435243483166480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P08LogPositive.lo = N3.frac (319014299457) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G000082P08LogPositive.hi = N3.frac (79753575733) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G000082P08LogValue.lo = N3.frac (319014299457) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G000082P08LogValue.hi = N3.frac (79753575733) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319014299457 : Int) * 1099511627776 = (319014299457 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G000082P08LogPositive.lo = q11EdgeS001G000082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79753575733 : Int) * 274877906944 = (79753575733 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G000082P08LogPositive.hi = q11EdgeS001G000082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P08AtanMagnitude : Rat := ((1443810067261668215191 : Rat) / 88946765925000000000)
def q11EdgeS001G000082P08AtanReduced : Rat := ((88946765925000000000 : Rat) / 1443810067261668215191)
def q11EdgeS001G000082P08AtanRatio : Rat := ((88946765925000000000 : Rat) / 1443810067261668215191)
def q11EdgeS001G000082P08AtanDown : Rat := ((16934014661 : Rat) / 274877906944)
def q11EdgeS001G000082P08AtanUp : Rat := ((67736058645 : Rat) / 1099511627776)
def q11EdgeS001G000082P08AtanIndex : Nat := 0
theorem q11EdgeS001G000082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P08AtanArgument = q11EdgeS001G000082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P08AtanArgument = N3.frac (1443810067261668215191) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (1443810067261668215191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443810067261668215191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P08AtanMagnitude = N3.frac (1443810067261668215191) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443810067261668215191 : Int) * 88946765925000000000 = (1443810067261668215191 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082P08AtanArgument = q11EdgeS001G000082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P08AtanMagnitude = q11EdgeS001G000082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P08AtanMagnitude = N3.frac (1443810067261668215191) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (1443810067261668215191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1354863301336668215190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (1443810067261668215191 : Int) = (88946765925000000000 : Int) * 1 * (1443810067261668215191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P08AtanMagnitude) = N3.frac (88946765925000000000) (1443810067261668215191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P08AtanReduced = N3.frac (88946765925000000000) (1443810067261668215191) := rfl
  have hInt14 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 1443810067261668215191 = (88946765925000000000 : Int) * 1443810067261668215191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P08AtanMagnitude) = q11EdgeS001G000082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P08AtanIndex_exact : atIdx q11EdgeS001G000082P08AtanReduced = q11EdgeS001G000082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P08AtanReduced = N3.frac (88946765925000000000) (1443810067261668215191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1443810067261668215191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443810067261668215190 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (88946765925000000000 : Int) * 8 < (1 : Int) * 1443810067261668215191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732235939861668215190 rfl
  have hBridge13 : q11EdgeS001G000082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P08AtanIndex]
theorem q11EdgeS001G000082P08AtanRatio_exact : (q11EdgeS001G000082P08AtanReduced - (q11EdgeS001G000082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P08AtanReduced * ((q11EdgeS001G000082P08AtanIndex : Rat) / 4)) = q11EdgeS001G000082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P08AtanReduced = N3.frac (88946765925000000000) (1443810067261668215191) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 1 - (0 : Int) * 1443810067261668215191) * (1443810067261668215191 : Int) = (88946765925000000000 : Int) * 1443810067261668215191 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P08AtanReduced - ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (88946765925000000000) (1443810067261668215191) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1443810067261668215191 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P08AtanReduced * ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P08AtanReduced * ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (88946765925000000000 : Int) * 1 * (1443810067261668215191 : Int) = (88946765925000000000 : Int) * 1443810067261668215191 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P08AtanReduced - ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P08AtanReduced * ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (88946765925000000000) (1443810067261668215191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P08AtanRatio = N3.frac (88946765925000000000) (1443810067261668215191) := rfl
  have hInt35 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1443810067261668215191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (88946765925000000000 : Int) * 1443810067261668215191 = (88946765925000000000 : Int) * 1443810067261668215191 := rfl
  have hBridge38 : ((q11EdgeS001G000082P08AtanReduced - ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P08AtanReduced * ((q11EdgeS001G000082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P08AtanDown_exact : rdn q11EdgeS001G000082P08AtanRatio = q11EdgeS001G000082P08AtanDown := by
  have hBridge1 : q11EdgeS001G000082P08AtanRatio = N3.frac (88946765925000000000) (1443810067261668215191) := rfl
  have hInt2 : 0 < (1443810067261668215191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67736058644 : Int) * 1443810067261668215191 ≤ (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773657615351612338996 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 < ((67736058644 : Int)+1) * 1443810067261668215191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670152451910055876194 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P08AtanRatio) = N3.frac (67736058644) 1099511627776 := root129_rdn_cert (67736058644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67736058644 : Int) * 274877906944 = (16934014661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P08AtanRatio) = q11EdgeS001G000082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P08AtanUp_exact : rup q11EdgeS001G000082P08AtanRatio = q11EdgeS001G000082P08AtanUp := by
  have hBridge1 : q11EdgeS001G000082P08AtanRatio = N3.frac (88946765925000000000) (1443810067261668215191) := rfl
  have hInt2 : 0 < (1443810067261668215191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67736058645 : Int)-1) * 1443810067261668215191 < (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773657615351612338995 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 ≤ (67736058645 : Int) * 1443810067261668215191 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670152451910055876195 rfl
  have hBridge5 : (rup q11EdgeS001G000082P08AtanRatio) = N3.frac (67736058645) 1099511627776 := root129_rup_cert (67736058645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P08AtanUp = N3.frac (67736058645) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67736058645 : Int) * 1099511627776 = (67736058645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P08AtanRatio) = q11EdgeS001G000082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P08AtanH0 : Rat := ((8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G000082P08AtanH1 : Rat := ((37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G000082P08AtanH2 : Rat := ((298123901366786874994566293517039616691355482449662592410259673302209133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G000082P08AtanH3 : Rat := ((563526905032921611843843402972263906990852090575 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G000082P08AtanH4 : Rat := ((828555653312206891106207 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G000082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P08AtanP1 : Rat := ((286760852538962944921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G000082P08AtanP2 : Rat := ((82231786548872850854431121381916879696241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G000082P08AtanP3 : Rat := ((23580857216556804195181183332482910077025902994457321293741961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G000082P08AtanP4 : Rat := ((6762066719019385926604400655506216415167923462777840354923177229235020988429530081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G000082P08AtanP5 : Rat := ((1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G000082P08AtanP6 : Rat := ((556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G000082P08AtanH6_exact : hsum (-q11EdgeS001G000082P08AtanDown ^ 2) 6 0 = q11EdgeS001G000082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge8 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (-286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P08AtanH5_exact : hsum (-q11EdgeS001G000082P08AtanDown ^ 2) 5 1 = q11EdgeS001G000082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge8 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (-286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-286760852538962944921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH6)) = q11EdgeS001G000082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P08AtanDown ^ 2) 5 0 q11EdgeS001G000082P08AtanH6 q11EdgeS001G000082P08AtanH5 q11EdgeS001G000082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_971c5282660329ae : q11EdgeS001G000082P08AtanH4 = N3.frac (828555653312206891106207) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanH4_exact : hsum (-q11EdgeS001G000082P08AtanDown ^ 2) 4 2 = q11EdgeS001G000082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge8 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (-286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P08AtanH4 = N3.frac (828555653312206891106207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_971c5282660329ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-286760852538962944921 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-286760852538962944921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH5) = N3.frac (-286760852538962944921) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-286760852538962944921 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828555653312206891106207 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH5)) = N3.frac (828555653312206891106207) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828555653312206891106207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828555653312206891106207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH5)) = q11EdgeS001G000082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P08AtanDown ^ 2) 4 1 q11EdgeS001G000082P08AtanH5 q11EdgeS001G000082P08AtanH4 q11EdgeS001G000082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f5563359b392dbf : q11EdgeS001G000082P08AtanH3 = N3.frac (563526905032921611843843402972263906990852090575) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanH3_exact : hsum (-q11EdgeS001G000082P08AtanDown ^ 2) 3 3 = q11EdgeS001G000082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge8 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (-286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P08AtanH3 = N3.frac (563526905032921611843843402972263906990852090575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4f5563359b392dbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P08AtanH4 = N3.frac (828555653312206891106207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_971c5282660329ae
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-286760852538962944921 : Int) * (828555653312206891106207 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-237597325519785865033977275676595288102224647 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH4) = N3.frac (-237597325519785865033977275676595288102224647) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-237597325519785865033977275676595288102224647 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563526905032921611843843402972263906990852090575 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH4)) = N3.frac (563526905032921611843843402972263906990852090575) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563526905032921611843843402972263906990852090575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563526905032921611843843402972263906990852090575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH4)) = q11EdgeS001G000082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P08AtanDown ^ 2) 3 2 q11EdgeS001G000082P08AtanH4 q11EdgeS001G000082P08AtanH3 q11EdgeS001G000082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d32150d81c2d5299 : q11EdgeS001G000082P08AtanH2 = N3.frac (298123901366786874994566293517039616691355482449662592410259673302209133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanH2_exact : hsum (-q11EdgeS001G000082P08AtanDown ^ 2) 2 4 = q11EdgeS001G000082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge8 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (-286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P08AtanH2 = N3.frac (298123901366786874994566293517039616691355482449662592410259673302209133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d32150d81c2d5299
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P08AtanH3 = N3.frac (563526905032921611843843402972263906990852090575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4f5563359b392dbf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-286760852538962944921 : Int) * (563526905032921611843843402972263906990852090575 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-161597455715883809740313953566809643586634981493455052043431428219575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH3) = N3.frac (-161597455715883809740313953566809643586634981493455052043431428219575) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-161597455715883809740313953566809643586634981493455052043431428219575 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298123901366786874994566293517039616691355482449662592410259673302209133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH3)) = N3.frac (298123901366786874994566293517039616691355482449662592410259673302209133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298123901366786874994566293517039616691355482449662592410259673302209133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298123901366786874994566293517039616691355482449662592410259673302209133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH3)) = q11EdgeS001G000082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P08AtanDown ^ 2) 2 3 q11EdgeS001G000082P08AtanH3 q11EdgeS001G000082P08AtanH2 q11EdgeS001G000082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48c326d9da38ec26 : q11EdgeS001G000082P08AtanH1 = N3.frac (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanH1_exact : hsum (-q11EdgeS001G000082P08AtanDown ^ 2) 1 5 = q11EdgeS001G000082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge8 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (-286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P08AtanH1 = N3.frac (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48c326d9da38ec26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P08AtanH2 = N3.frac (298123901366786874994566293517039616691355482449662592410259673302209133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d32150d81c2d5299
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-286760852538962944921 : Int) * (298123901366786874994566293517039616691355482449662592410259673302209133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-85490264118181504607840516825870502427273861487934269256443679405628001398547311136702163493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH2) = N3.frac (-85490264118181504607840516825870502427273861487934269256443679405628001398547311136702163493) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-85490264118181504607840516825870502427273861487934269256443679405628001398547311136702163493 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH2)) = N3.frac (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH2)) = q11EdgeS001G000082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P08AtanDown ^ 2) 1 4 q11EdgeS001G000082P08AtanH2 q11EdgeS001G000082P08AtanH1 q11EdgeS001G000082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5458c89f351d5bf5 : q11EdgeS001G000082P08AtanH0 = N3.frac (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanH0_exact : hsum (-q11EdgeS001G000082P08AtanDown ^ 2) 0 6 = q11EdgeS001G000082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge8 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (-286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P08AtanH0 = N3.frac (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5458c89f351d5bf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P08AtanH1 = N3.frac (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48c326d9da38ec26
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-286760852538962944921 : Int) * (37558934578543121369633035804979437913803862053458567642499431824663338418227915019132481344987 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10770432100198160391242154945947357417184651737215258453378040429416347631265190634341381676243946253264288480461027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH1) = N3.frac (-10770432100198160391242154945947357417184651737215258453378040429416347631265190634341381676243946253264288480461027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10770432100198160391242154945947357417184651737215258453378040429416347631265190634341381676243946253264288480461027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH1)) = N3.frac (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P08AtanDown ^ 2)) * q11EdgeS001G000082P08AtanH1)) = q11EdgeS001G000082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P08AtanDown ^ 2) 0 5 q11EdgeS001G000082P08AtanH1 q11EdgeS001G000082P08AtanH0 q11EdgeS001G000082P08AtanH1_exact hBridge33
theorem q11EdgeS001G000082P08AtanP0_exact : (q11EdgeS001G000082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_57c7cdb21621aa6a : q11EdgeS001G000082P08AtanP1 = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanP1_exact : (q11EdgeS001G000082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P08AtanP1 = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_57c7cdb21621aa6a
  have hBridge2 : q11EdgeS001G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge10 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (286760852538962944921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08AtanP0 * (q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286760852538962944921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (286760852538962944921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P08AtanP0 * (q11EdgeS001G000082P08AtanDown ^ 2)) = q11EdgeS001G000082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08AtanDown ^ 2) 0 q11EdgeS001G000082P08AtanP0 q11EdgeS001G000082P08AtanP1 q11EdgeS001G000082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c9962c0b2942d21f : q11EdgeS001G000082P08AtanP2 = N3.frac (82231786548872850854431121381916879696241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanP2_exact : (q11EdgeS001G000082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P08AtanP2 = N3.frac (82231786548872850854431121381916879696241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c9962c0b2942d21f
  have hBridge2 : q11EdgeS001G000082P08AtanP1 = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_57c7cdb21621aa6a
  have hBridge3 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge10 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286760852538962944921 : Int) * (286760852538962944921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (82231786548872850854431121381916879696241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08AtanP1 * (q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (82231786548872850854431121381916879696241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82231786548872850854431121381916879696241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (82231786548872850854431121381916879696241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P08AtanP1 * (q11EdgeS001G000082P08AtanDown ^ 2)) = q11EdgeS001G000082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08AtanDown ^ 2) 1 q11EdgeS001G000082P08AtanP1 q11EdgeS001G000082P08AtanP2 q11EdgeS001G000082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c4a0d32400a713c7 : q11EdgeS001G000082P08AtanP3 = N3.frac (23580857216556804195181183332482910077025902994457321293741961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanP3_exact : (q11EdgeS001G000082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P08AtanP3 = N3.frac (23580857216556804195181183332482910077025902994457321293741961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c4a0d32400a713c7
  have hBridge2 : q11EdgeS001G000082P08AtanP2 = N3.frac (82231786548872850854431121381916879696241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c9962c0b2942d21f
  have hBridge3 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge10 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82231786548872850854431121381916879696241 : Int) * (286760852538962944921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (23580857216556804195181183332482910077025902994457321293741961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08AtanP2 * (q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (23580857216556804195181183332482910077025902994457321293741961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23580857216556804195181183332482910077025902994457321293741961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (23580857216556804195181183332482910077025902994457321293741961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P08AtanP2 * (q11EdgeS001G000082P08AtanDown ^ 2)) = q11EdgeS001G000082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08AtanDown ^ 2) 2 q11EdgeS001G000082P08AtanP2 q11EdgeS001G000082P08AtanP3 q11EdgeS001G000082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_65b0a9b6fba0930b : q11EdgeS001G000082P08AtanP4 = N3.frac (6762066719019385926604400655506216415167923462777840354923177229235020988429530081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanP4_exact : (q11EdgeS001G000082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P08AtanP4 = N3.frac (6762066719019385926604400655506216415167923462777840354923177229235020988429530081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65b0a9b6fba0930b
  have hBridge2 : q11EdgeS001G000082P08AtanP3 = N3.frac (23580857216556804195181183332482910077025902994457321293741961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c4a0d32400a713c7
  have hBridge3 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge10 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23580857216556804195181183332482910077025902994457321293741961 : Int) * (286760852538962944921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6762066719019385926604400655506216415167923462777840354923177229235020988429530081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08AtanP3 * (q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (6762066719019385926604400655506216415167923462777840354923177229235020988429530081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6762066719019385926604400655506216415167923462777840354923177229235020988429530081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6762066719019385926604400655506216415167923462777840354923177229235020988429530081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P08AtanP3 * (q11EdgeS001G000082P08AtanDown ^ 2)) = q11EdgeS001G000082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08AtanDown ^ 2) 3 q11EdgeS001G000082P08AtanP3 q11EdgeS001G000082P08AtanP4 q11EdgeS001G000082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_259f0336f65228f3 : q11EdgeS001G000082P08AtanP5 = N3.frac (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanP5_exact : (q11EdgeS001G000082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P08AtanP5 = N3.frac (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_259f0336f65228f3
  have hBridge2 : q11EdgeS001G000082P08AtanP4 = N3.frac (6762066719019385926604400655506216415167923462777840354923177229235020988429530081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_65b0a9b6fba0930b
  have hBridge3 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge10 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6762066719019385926604400655506216415167923462777840354923177229235020988429530081 : Int) * (286760852538962944921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08AtanP4 * (q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P08AtanP4 * (q11EdgeS001G000082P08AtanDown ^ 2)) = q11EdgeS001G000082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08AtanDown ^ 2) 4 q11EdgeS001G000082P08AtanP4 q11EdgeS001G000082P08AtanP5 q11EdgeS001G000082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_87f91bff03a50d3f : q11EdgeS001G000082P08AtanP6 = N3.frac (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanP6_exact : (q11EdgeS001G000082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P08AtanP6 = N3.frac (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_87f91bff03a50d3f
  have hBridge2 : q11EdgeS001G000082P08AtanP5 = N3.frac (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_259f0336f65228f3
  have hBridge3 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16934014661 : Int) * (16934014661 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (286760852538962944921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P08AtanDown ^ 2) = (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanDown) := pow_two q11EdgeS001G000082P08AtanDown
  have hBridge10 : (q11EdgeS001G000082P08AtanDown ^ 2) = N3.frac (286760852538962944921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1939096017271347105464859879214051249559752668398219389132829461672225387066450195938412811335915668601 : Int) * (286760852538962944921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P08AtanP5 * (q11EdgeS001G000082P08AtanDown ^ 2)) = N3.frac (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P08AtanP5 * (q11EdgeS001G000082P08AtanDown ^ 2)) = q11EdgeS001G000082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P08AtanDown ^ 2) 5 q11EdgeS001G000082P08AtanP5 q11EdgeS001G000082P08AtanP6 q11EdgeS001G000082P08AtanP5_exact hBridge19
def q11EdgeS001G000082P08AtanSeries : QI := ⟨((141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Rat) / (45045 * 2 ^ 494)), ((141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G000082P08AtanShifted : QI := ⟨((141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Rat) / (45045 * 2 ^ 494)), ((141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G000082P08AtanPositive : QI := ⟨((66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G000082P08AtanValue : QI := ⟨((207432283081 : Rat) / 137438953472), ((829729132325 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a98b9a0ba063d09c : q11EdgeS001G000082P08AtanSeries.lo = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_939fe9a719bcf138 : q11EdgeS001G000082P08AtanSeries.hi = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanSeries_exact : atser q11EdgeS001G000082P08AtanRatio = q11EdgeS001G000082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P08AtanRatio q11EdgeS001G000082P08AtanDown q11EdgeS001G000082P08AtanUp q11EdgeS001G000082P08AtanH0 q11EdgeS001G000082P08AtanP6 q11EdgeS001G000082P08AtanSeries
    q11EdgeS001G000082P08AtanDown_exact q11EdgeS001G000082P08AtanUp_exact q11EdgeS001G000082P08AtanH0_exact q11EdgeS001G000082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P08AtanDown = N3.frac (16934014661) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082P08AtanUp = N3.frac (67736058645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P08AtanH0 = N3.frac (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5458c89f351d5bf5
  have hBridge7 : q11EdgeS001G000082P08AtanP6 = N3.frac (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_87f91bff03a50d3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16934014661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16934014661 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16934014661 : Int) * (8522226534806481244017937466741404007245396384022958035574174249927547773508599482400060654147270597208921085670358813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (144315509084776180184021271608780135354417692591801157535000826301241772184372531044539638584619130746270095344733893152472557393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanH0) = N3.frac (144315509084776180184021271608780135354417692591801157535000826301241772184372531044539638584619130746270095344733893152472557393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16934014661 : Int) * (556056827067639111103984589738168479877244716484891070226942011519500127835338730647859300026946877272372288977301652125521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9416274461912542346091882938144215189529345509239933768211016620268046052155000258691979414921516114798520031791754873313094426263381 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanP6) = N3.frac (9416274461912542346091882938144215189529345509239933768211016620268046052155000258691979414921516114798520031791754873313094426263381) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9416274461912542346091882938144215189529345509239933768211016620268046052155000258691979414921516114798520031791754873313094426263381 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9416274461912542346091882938144215189529345509239933768211016620268046052155000258691979414921516114798520031791754873313094426263381 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanP6) / (13 : Rat)) = N3.frac (9416274461912542346091882938144215189529345509239933768211016620268046052155000258691979414921516114798520031791754873313094426263381) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((144315509084776180184021271608780135354417692591801157535000826301241772184372531044539638584619130746270095344733893152472557393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9416274461912542346091882938144215189529345509239933768211016620268046052155000258691979414921516114798520031791754873313094426263381 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanH0) - ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanP6) / (13 : Rat))) = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((144315509084776180184021271608780135354417692591801157535000826301241772184372531044539638584619130746270095344733893152472557393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9416274461912542346091882938144215189529345509239933768211016620268046052155000258691979414921516114798520031791754873313094426263381 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141754230396525131501614916495250573159628513283548197370517987439916166750221063782696768780690373715217925891050619573623023483753626209720897810756989 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanH0) + ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanP6) / (13 : Rat))) = N3.frac (141754230396525131501614916495250573159628513283548197370517987439916166750221063782696768780690373715217925891050619573623023483753626209720897810756989) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67736058645 : Int) * 274877906944 - (16934014661 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G000082P08AtanUp - q11EdgeS001G000082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((141754230396525131501614916495250573159628513283548197370517987439916166750221063782696768780690373715217925891050619573623023483753626209720897810756989 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanH0) + ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P08AtanUp - q11EdgeS001G000082P08AtanDown)) = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P08AtanSeries.lo = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a98b9a0ba063d09c
  have hBridge52 : q11EdgeS001G000082P08AtanSeries.hi = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_939fe9a719bcf138
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanH0) - ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanP6) / (13 : Rat))) = q11EdgeS001G000082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanH0) + ((q11EdgeS001G000082P08AtanDown * q11EdgeS001G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P08AtanUp - q11EdgeS001G000082P08AtanDown)) = q11EdgeS001G000082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_245ea77dc32bf5d2 : q11EdgeS001G000082P08AtanShifted.lo = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c378596cd915e6a : q11EdgeS001G000082P08AtanShifted.hi = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanShifted_exact : atanS q11EdgeS001G000082P08AtanReduced = q11EdgeS001G000082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P08AtanReduced q11EdgeS001G000082P08AtanRatio q11EdgeS001G000082P08AtanIndex q11EdgeS001G000082P08AtanSeries q11EdgeS001G000082P08AtanShifted
    q11EdgeS001G000082P08AtanIndex_exact q11EdgeS001G000082P08AtanRatio_exact q11EdgeS001G000082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P08AtanSeries.lo = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a98b9a0ba063d09c
  have hBridge5 : q11EdgeS001G000082P08AtanSeries.hi = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_939fe9a719bcf138
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P08AtanSeries.lo) = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P08AtanSeries.hi) = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P08AtanShifted.lo = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_245ea77dc32bf5d2
  have hBridge17 : q11EdgeS001G000082P08AtanShifted.hi = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c378596cd915e6a
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P08AtanSeries.lo) = q11EdgeS001G000082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P08AtanSeries.hi) = q11EdgeS001G000082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e8af8cbbbf3f0c69 : q11EdgeS001G000082P08AtanPositive.lo = N3.frac (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22d5d07a6025430c : q11EdgeS001G000082P08AtanPositive.hi = N3.frac (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P08AtanPositive_exact : atanP q11EdgeS001G000082P08AtanMagnitude = q11EdgeS001G000082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P08AtanMagnitude q11EdgeS001G000082P08AtanReduced q11EdgeS001G000082P08AtanShifted q11EdgeS001G000082P08AtanPositive
    q11EdgeS001G000082P08AtanReduced_exact q11EdgeS001G000082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P08AtanMagnitude = N3.frac (1443810067261668215191) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (1443810067261668215191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1354863301336668215190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS001G000082P08AtanShifted.lo = N3.frac (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_245ea77dc32bf5d2
  have hBridge24 : q11EdgeS001G000082P08AtanShifted.hi = N3.frac (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c378596cd915e6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (141754230398620520323112235687877407778912683795545622976416242929540469215634945173613121385888983371499620598934430631911296122794654442063998430246269 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P08AtanShifted.hi) = N3.frac (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (141754230396525066246832895441332114742879751944136933932153608407175153047875885325137627346538580979800580484943944019879203166892354149976523805526659 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P08AtanShifted.lo) = N3.frac (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P08AtanPositive.lo = N3.frac (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e8af8cbbbf3f0c69
  have hBridge46 : q11EdgeS001G000082P08AtanPositive.hi = N3.frac (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22d5d07a6025430c
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P08AtanShifted.hi) = q11EdgeS001G000082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P08AtanShifted.lo) = q11EdgeS001G000082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P08AtanValue_exact : atanI q11EdgeS001G000082P08AtanArgument = q11EdgeS001G000082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P08AtanArgument q11EdgeS001G000082P08AtanMagnitude q11EdgeS001G000082P08AtanPositive q11EdgeS001G000082P08AtanValue
    q11EdgeS001G000082P08AtanMagnitude_exact q11EdgeS001G000082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P08AtanArgument = N3.frac (1443810067261668215191) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (1443810067261668215191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443810067261668215191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P08AtanPositive.lo = N3.frac (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e8af8cbbbf3f0c69
  have hBridge10 : q11EdgeS001G000082P08AtanPositive.hi = N3.frac (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22d5d07a6025430c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1659458264648 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22502034206730715639143408356391820699503556161756607175580640934859810756056356679299903885656724885173949319883280353995721528293124523978937281691384978296052645888 rfl
  have hInt13 : (66322523069111483096793443916627714178396438472391469987746233856450194571032041321687346609920852952924606961502649600404491783004541119867247885540243454407110571063 : Int) * 1099511627776 < ((1659458264648 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21441454371076743755414106398618546876260694880850775790185210704616711111173750307674842493247961315105551965230395061105982866854856979652888023908615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P08AtanPositive.lo) = N3.frac (1659458264648) 1099511627776 := root129_rdn_cert (1659458264648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1659458264650 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22503402940278849093521151952531586521866591109607162703723208493688897775305786742308077700332463520619483788851877026262331418946396322652560780586226466087675887615 rfl
  have hInt17 : (66322523069151450711688289156577628188855571944821625300132627944197359983323316026823730188940658318633769636001056519336799265548241140087125048887130708421851728841 : Int) * 1099511627776 ≤ (1659458264650 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21440085637528610301036362802478781053897659933000220262042643145787624091924320244666668678572222679660017496261798388839372976201585180979264525013773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G000082P08AtanPositive.hi) = N3.frac (1659458264650) 1099511627776 := root129_rup_cert (1659458264650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P08AtanValue.lo = N3.frac (207432283081) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G000082P08AtanValue.hi = N3.frac (829729132325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659458264648 : Int) * 137438953472 = (207432283081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P08AtanPositive.lo) = q11EdgeS001G000082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659458264650 : Int) * 549755813888 = (829729132325 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P08AtanPositive.hi) = q11EdgeS001G000082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P08 : EV := ⟨⟨((-966734167785 : Rat) / 1099511627776), ((-966734165779 : Rat) / 1099511627776)⟩, ⟨((319014299457 : Rat) / 2199023255552), ((79753575733 : Rat) / 549755813888)⟩, ⟨((207432283081 : Rat) / 137438953472), ((829729132325 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G000082P08AtU_exact : edge q11EdgeS001G000082P08U q11EdgeS001G000082Y = q11EdgeS001G000082P08 := by
  refine q11Edge082_exact q11EdgeS001G000082P08U q11EdgeS001G000082Y q11EdgeS001G000082P08LogArgument q11EdgeS001G000082P08AtanArgument q11EdgeS001G000082P08LogValue q11EdgeS001G000082P08AtanValue q11EdgeS001G000082P08
    q11EdgeS001G000082P08LogArgument_exact q11EdgeS001G000082P08AtanArgument_exact q11EdgeS001G000082P08LogValue_exact q11EdgeS001G000082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P08U = N3.frac (1443810067261668215191) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (1443810067261668215191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443810067261668215191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P08LogValue.lo = N3.frac (319014299457) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G000082P08LogValue.hi = N3.frac (79753575733) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319014299457 : Int) * (2199023255552 : Int) = (319014299457 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.lo) = N3.frac (319014299457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79753575733 : Int) * (549755813888 : Int) = (79753575733 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.hi) = N3.frac (79753575733) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P08AtanValue.lo = N3.frac (207432283081) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G000082P08AtanValue.hi = N3.frac (829729132325) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319014299457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880008956095 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880008956095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1443810067261668215191 : Int) * (-1880008956095 : Int) * (550286623971118164201143533568000 : Int) = (-542875171470412119289894746207829 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.lo) - (1 : Rat))) = N3.frac (-542875171470412119289894746207829) (550286623971118164201143533568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (207432283081 : Int) * (537389281221795082227679232 : Int) = (57657596026543890046640625 : Int) * 250241384479121809 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.lo) = N3.frac (57657596026543890046640625) (537389281221795082227679232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-542875171470412119289894746207829 : Int) * 537389281221795082227679232 + (57657596026543890046640625 : Int) * 550286623971118164201143533568000) * (550286623971118164201143533568000 : Int) = (-483833793139231175882134746207829 : Int) * 550286623971118164201143533568000 * 537389281221795082227679232 := rfl
  have hBridge57 : ((q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.lo)) = N3.frac (-483833793139231175882134746207829) (550286623971118164201143533568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79753575733 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470002238155 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470002238155) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137571655992779541050285883392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1443810067261668215191 : Int) * (-470002238155 : Int) * (137571655992779541050285883392000 : Int) = (-135718792616741030635758834162521 : Int) * 1251206922395609045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.hi) - (1 : Rat))) = N3.frac (-135718792616741030635758834162521) (137571655992779541050285883392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (829729132325 : Int) * (2149557124887180328910716928 : Int) = (230630384106453518830078125 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.hi) = N3.frac (230630384106453518830078125) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137571655992779541050285883392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137571655992779541050285883392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-135718792616741030635758834162521 : Int) * 2149557124887180328910716928 + (230630384106453518830078125 : Int) * 137571655992779541050285883392000) * (137571655992779541050285883392000 : Int) = (-120958448033928005430633834162521 : Int) * 137571655992779541050285883392000 * 2149557124887180328910716928 := rfl
  have hBridge77 : ((q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.hi)) = N3.frac (-120958448033928005430633834162521) (137571655992779541050285883392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550286623971118164201143533568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-966734167785 : Int) * 550286623971118164201143533568000 ≤ (-483833793139231175882134746207829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383619145556945748455984721821696 rfl
  have hInt80 : (-483833793139231175882134746207829 : Int) * 1099511627776 < ((-966734167785 : Int)+1) * 550286623971118164201143533568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166667478414172415745158811746303 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.lo))) = N3.frac (-966734167785) 1099511627776 := root129_rdn_cert (-966734167785 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137571655992779541050285883392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-966734165779 : Int)-1) * 137571655992779541050285883392000 < (-120958448033928005430633834162521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109979194470213656021974283976703 rfl
  have hInt84 : (-120958448033928005430633834162521 : Int) * 1099511627776 ≤ (-966734165779 : Int) * 137571655992779541050285883392000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27592461522565885028311599415296 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.hi))) = N3.frac (-966734165779) 1099511627776 := root129_rup_cert (-966734165779 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P08.g.lo = N3.frac (-966734167785) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-966734167785 : Int) * 1099511627776 = (-966734167785 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.lo))) = q11EdgeS001G000082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P08.g.hi = N3.frac (-966734165779) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-966734165779 : Int) * 1099511627776 = (-966734165779 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P08AtanValue.hi))) = q11EdgeS001G000082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P08.l.lo = N3.frac (319014299457) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319014299457 : Int) * 2199023255552 = (319014299457 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.lo) = q11EdgeS001G000082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P08.l.hi = N3.frac (79753575733) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79753575733 : Int) * 549755813888 = (79753575733 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P08LogValue.hi) = q11EdgeS001G000082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P08.a.lo = N3.frac (207432283081) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (207432283081 : Int) * 137438953472 = (207432283081 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G000082P08AtanValue.lo = q11EdgeS001G000082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P08.a.hi = N3.frac (829729132325) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (829729132325 : Int) * 549755813888 = (829729132325 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G000082P08AtanValue.hi = q11EdgeS001G000082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P08_exact : edge (q11EdgeS001G000082X - pinnedEdge 8) q11EdgeS001G000082Y = q11EdgeS001G000082P08 := by
  rw [q11EdgeS001G000082P08U_exact]
  exact q11EdgeS001G000082P08AtU_exact

end Li2Lean.P0.Q11Data
end
