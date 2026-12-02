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
def q11EdgeS001G000082P02U : Rat := ((2382215259058374998941 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082P02LogArgument : Rat := ((5682861067659077448551750721939361751121481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082P02AtanArgument : Rat := ((2382215259058374998941 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082P02U_exact : q11EdgeS001G000082X - pinnedEdge 2 = q11EdgeS001G000082P02U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (16 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (2382215259058374998941 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 2) = N3.frac (2382215259058374998941) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P02U = N3.frac (2382215259058374998941) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382215259058374998941 : Int) * 1251206922395609045000 = (2382215259058374998941 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 2) = q11EdgeS001G000082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P02LogArgument_exact : q11EdgeS001G000082P02U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P02LogArgument := by
  have hBridge1 : q11EdgeS001G000082P02U = N3.frac (2382215259058374998941) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382215259058374998941 : Int) * (2382215259058374998941 : Int) * (1565518762650691635176125496485812025000000 : Int) = (5674949540490560707446125721939361751121481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082P02U * q11EdgeS001G000082P02U) = N3.frac (5674949540490560707446125721939361751121481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02U ^ 2) = (q11EdgeS001G000082P02U * q11EdgeS001G000082P02U) := pow_two q11EdgeS001G000082P02U
  have hBridge8 : (q11EdgeS001G000082P02U ^ 2) = N3.frac (5674949540490560707446125721939361751121481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5674949540490560707446125721939361751121481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (5682861067659077448551750721939361751121481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P02U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (5682861067659077448551750721939361751121481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P02LogArgument = N3.frac (5682861067659077448551750721939361751121481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5682861067659077448551750721939361751121481 : Int) * 1565518762650691635176125496485812025000000 = (5682861067659077448551750721939361751121481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082P02U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P02AtanArgument_exact : q11EdgeS001G000082P02U / q11EdgeS001G000082Y = q11EdgeS001G000082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P02U = N3.frac (2382215259058374998941) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382215259058374998941 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (2382215259058374998941 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P02U / q11EdgeS001G000082Y) = N3.frac (2382215259058374998941) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P02AtanArgument = N3.frac (2382215259058374998941) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382215259058374998941 : Int) * 88946765925000000000 = (2382215259058374998941 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P02U / q11EdgeS001G000082Y) = q11EdgeS001G000082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P02LogK : Int := 2
def q11EdgeS001G000082P02LogDown : Rat := ((997811711363 : Rat) / 1099511627776)
def q11EdgeS001G000082P02LogUp : Rat := ((249452927841 : Rat) / 274877906944)
def q11EdgeS001G000082P02LogY : Rat := ((-101699916413 : Rat) / 2097323339139)
theorem q11EdgeS001G000082P02LogK_exact : logRed q11EdgeS001G000082P02LogArgument = q11EdgeS001G000082P02LogK := by
  have hBridge1 : q11EdgeS001G000082P02LogArgument = N3.frac (5682861067659077448551750721939361751121481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (63575469588488905176014902137019314836921 : Int) * 5682861067659077448551750721939361751121481 + (-230780090026414256878583237751390690123775 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P02LogArgument.num = (5682861067659077448551750721939361751121481 : Int) ∧ q11EdgeS001G000082P02LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (63575469588488905176014902137019314836921) (-230780090026414256878583237751390690123775) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5682861067659077448551750721939361751121481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5682861067659077448551750721939361751121481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5682861067659077448551750721939361751121481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6262075050602766540704501985943248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5682861067659077448551750721939361751121481 : Int) * 1 * (6262075050602766540704501985943248100000000 : Int) = (5682861067659077448551750721939361751121481 : Int) * 1565518762650691635176125496485812025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P02LogArgument / pow2z (2 : Int)) = N3.frac (5682861067659077448551750721939361751121481) (6262075050602766540704501985943248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6262075050602766540704501985943248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6262075050602766540704501985943248099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5682861067659077448551750721939361751121481 : Int) * 3 ≤ (4 : Int) * 6262075050602766540704501985943248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7999716999433833817162755777954907146635557 rfl
  have hBridge42 : (q11EdgeS001G000082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6262075050602766540704501985943248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6262075050602766540704501985943248099999999 rfl
  have hInt45 : (2 : Int) * 6262075050602766540704501985943248100000000 ≤ (5682861067659077448551750721939361751121481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4524433101771699264246248193931589053364443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G000082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5682861067659077448551750721939361751121481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G000082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G000082P02LogDown_exact : rdn (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK) = q11EdgeS001G000082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogArgument = N3.frac (5682861067659077448551750721939361751121481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6262075050602766540704501985943248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5682861067659077448551750721939361751121481 : Int) * 1 * (6262075050602766540704501985943248100000000 : Int) = (5682861067659077448551750721939361751121481 : Int) * 1565518762650691635176125496485812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK) = N3.frac (5682861067659077448551750721939361751121481) (6262075050602766540704501985943248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6262075050602766540704501985943248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997811711363 : Int) * 6262075050602766540704501985943248100000000 ≤ (5682861067659077448551750721939361751121481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1198208596873803781466238086195207529856256 rfl
  have hInt18 : (5682861067659077448551750721939361751121481 : Int) * 1099511627776 < ((997811711363 : Int)+1) * 6262075050602766540704501985943248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063866453728962759238263899748040570143743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK)) = N3.frac (997811711363) 1099511627776 := root129_rdn_cert (997811711363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P02LogDown = N3.frac (997811711363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997811711363 : Int) * 1099511627776 = (997811711363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK)) = q11EdgeS001G000082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P02LogUp_exact : rup (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK) = q11EdgeS001G000082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogArgument = N3.frac (5682861067659077448551750721939361751121481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6262075050602766540704501985943248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5682861067659077448551750721939361751121481 : Int) * 1 * (6262075050602766540704501985943248100000000 : Int) = (5682861067659077448551750721939361751121481 : Int) * 1565518762650691635176125496485812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK) = N3.frac (5682861067659077448551750721939361751121481) (6262075050602766540704501985943248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6262075050602766540704501985943248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997811711364 : Int)-1) * 6262075050602766540704501985943248100000000 < (5682861067659077448551750721939361751121481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198208596873803781466238086195207529856255 rfl
  have hInt18 : (5682861067659077448551750721939361751121481 : Int) * 1099511627776 ≤ (997811711364 : Int) * 6262075050602766540704501985943248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5063866453728962759238263899748040570143744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK)) = N3.frac (997811711364) 1099511627776 := root129_rup_cert (997811711364 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P02LogUp = N3.frac (249452927841) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997811711364 : Int) * 274877906944 = (249452927841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P02LogArgument / pow2z q11EdgeS001G000082P02LogK)) = q11EdgeS001G000082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P02LogY_exact : logCoordinate q11EdgeS001G000082P02LogDown = q11EdgeS001G000082P02LogY := by
  have hBridge1 : q11EdgeS001G000082P02LogDown = N3.frac (997811711363) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997811711363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101699916413 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P02LogDown - (1 : Rat)) = N3.frac (-101699916413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997811711363 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097323339139 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P02LogDown + (1 : Rat)) = N3.frac (2097323339139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101699916413 : Int) * 1099511627776 * (2097323339139 : Int) = (-101699916413 : Int) * 1099511627776 * (2097323339139 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P02LogDown - (1 : Rat)) / (q11EdgeS001G000082P02LogDown + (1 : Rat))) = N3.frac (-101699916413) (2097323339139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P02LogDown = ((q11EdgeS001G000082P02LogDown - (1 : Rat)) / (q11EdgeS001G000082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P02LogDown = N3.frac (-101699916413) (2097323339139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt23 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101699916413 : Int) * 2097323339139 = (-101699916413 : Int) * 2097323339139 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P02LogDown = q11EdgeS001G000082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P02LogH0 : Rat := ((90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876 : Rat) / 90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055)
def q11EdgeS001G000082P02LogH1 : Rat := ((6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309 : Rat) / 20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455)
def q11EdgeS001G000082P02LogH2 : Rat := ((937810622225902889642609687015953705099467001917952585711755350859285972896 : Rat) / 4681176626284191620924067236928468860362250517650820048436514321880929853855)
def q11EdgeS001G000082P02LogH3 : Rat := ((30461496903356612842504051026482605927327996849825 : Rat) / 212840487057588610072155845457999583402910333315451)
def q11EdgeS001G000082P02LogH4 : Rat := ((5386611437206057064772628 : Rat) / 48386417077868812901874531)
def q11EdgeS001G000082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P02LogP1 : Rat := ((10342872998411186786569 : Rat) / 4398765188897164809261321)
def q11EdgeS001G000082P02LogP2 : Rat := ((106975021861263213428046872901172940358791761 : Rat) / 19349135187053510006559622314363598491173666665041)
def q11EdgeS001G000082P02LogP3 : Rat := ((1106429065113305707817938363676448931731354204408838152113022658009 : Rat) / 85112302296076211289528495216881252006586373048196728153391169488744179161)
def q11EdgeS001G000082P02LogP4 : Rat := ((11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121 : Rat) / 374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681)
def q11EdgeS001G000082P02LogP5 : Rat := ((118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849 : Rat) / 1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601)
def q11EdgeS001G000082P02LogP6 : Rat := ((1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081 : Rat) / 7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921)
theorem q11EdgeS001G000082P02LogH6_exact : hsum (q11EdgeS001G000082P02LogY ^ 2) 6 0 = q11EdgeS001G000082P02LogH6 := by
  have hBridge1 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt2 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge6 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge8 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P02LogH5_exact : hsum (q11EdgeS001G000082P02LogY ^ 2) 5 1 = q11EdgeS001G000082P02LogH5 := by
  have hBridge1 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt2 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge6 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge8 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10342872998411186786569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4398765188897164809261321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH6)) = q11EdgeS001G000082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 5 0 q11EdgeS001G000082P02LogH6 q11EdgeS001G000082P02LogH5 q11EdgeS001G000082P02LogH6_exact hBridge32
theorem q11EdgeS001G000082P02LogH4_exact : hsum (q11EdgeS001G000082P02LogY ^ 2) 4 2 = q11EdgeS001G000082P02LogH4 := by
  have hBridge1 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt2 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge6 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge8 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogH4 = N3.frac (5386611437206057064772628) (48386417077868812901874531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48386417077868812901874531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10342872998411186786569 : Int) * (1 : Int) * (48386417077868812901874531 : Int) = (10342872998411186786569 : Int) * 4398765188897164809261321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH5) = N3.frac (10342872998411186786569) (48386417077868812901874531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48386417077868812901874531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48386417077868812901874531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48386417077868812901874531 + (10342872998411186786569 : Int) * 9) * (48386417077868812901874531 : Int) = (5386611437206057064772628 : Int) * 9 * 48386417077868812901874531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH5)) = N3.frac (5386611437206057064772628) (48386417077868812901874531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48386417077868812901874531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48386417077868812901874531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5386611437206057064772628 : Int) * 48386417077868812901874531 = (5386611437206057064772628 : Int) * 48386417077868812901874531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH5)) = q11EdgeS001G000082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 4 1 q11EdgeS001G000082P02LogH5 q11EdgeS001G000082P02LogH4 q11EdgeS001G000082P02LogH5_exact hBridge32
theorem q11EdgeS001G000082P02LogH3_exact : hsum (q11EdgeS001G000082P02LogY ^ 2) 3 3 = q11EdgeS001G000082P02LogH3 := by
  have hBridge1 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt2 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge6 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge8 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogH3 = N3.frac (30461496903356612842504051026482605927327996849825) (212840487057588610072155845457999583402910333315451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P02LogH4 = N3.frac (5386611437206057064772628) (48386417077868812901874531) := rfl
  have hInt19 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48386417077868812901874531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212840487057588610072155845457999583402910333315451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10342872998411186786569 : Int) * (5386611437206057064772628 : Int) * (212840487057588610072155845457999583402910333315451 : Int) = (55713037986811403624644532482665441197949233332 : Int) * 4398765188897164809261321 * 48386417077868812901874531 := rfl
  have hBridge23 : ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH4) = N3.frac (55713037986811403624644532482665441197949233332) (212840487057588610072155845457999583402910333315451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212840487057588610072155845457999583402910333315451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212840487057588610072155845457999583402910333315451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212840487057588610072155845457999583402910333315451 + (55713037986811403624644532482665441197949233332 : Int) * 7) * (212840487057588610072155845457999583402910333315451 : Int) = (30461496903356612842504051026482605927327996849825 : Int) * 7 * 212840487057588610072155845457999583402910333315451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH4)) = N3.frac (30461496903356612842504051026482605927327996849825) (212840487057588610072155845457999583402910333315451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212840487057588610072155845457999583402910333315451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212840487057588610072155845457999583402910333315451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30461496903356612842504051026482605927327996849825 : Int) * 212840487057588610072155845457999583402910333315451 = (30461496903356612842504051026482605927327996849825 : Int) * 212840487057588610072155845457999583402910333315451 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH4)) = q11EdgeS001G000082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 3 2 q11EdgeS001G000082P02LogH4 q11EdgeS001G000082P02LogH3 q11EdgeS001G000082P02LogH4_exact hBridge32
theorem q11EdgeS001G000082P02LogH2_exact : hsum (q11EdgeS001G000082P02LogY ^ 2) 2 4 = q11EdgeS001G000082P02LogH2 := by
  have hBridge1 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt2 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge6 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge8 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogH2 = N3.frac (937810622225902889642609687015953705099467001917952585711755350859285972896) (4681176626284191620924067236928468860362250517650820048436514321880929853855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P02LogH3 = N3.frac (30461496903356612842504051026482605927327996849825) (212840487057588610072155845457999583402910333315451) := rfl
  have hInt19 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212840487057588610072155845457999583402910333315451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (936235325256838324184813447385693772072450103530164009687302864376185970771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10342872998411186786569 : Int) * (30461496903356612842504051026482605927327996849825 : Int) * (936235325256838324184813447385693772072450103530164009687302864376185970771 : Int) = (315059393812913091559247926051986605403379677557715204890497296620000425 : Int) * 4398765188897164809261321 * 212840487057588610072155845457999583402910333315451 := rfl
  have hBridge23 : ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH3) = N3.frac (315059393812913091559247926051986605403379677557715204890497296620000425) (936235325256838324184813447385693772072450103530164009687302864376185970771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (936235325256838324184813447385693772072450103530164009687302864376185970771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4681176626284191620924067236928468860362250517650820048436514321880929853855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 936235325256838324184813447385693772072450103530164009687302864376185970771 + (315059393812913091559247926051986605403379677557715204890497296620000425 : Int) * 5) * (4681176626284191620924067236928468860362250517650820048436514321880929853855 : Int) = (937810622225902889642609687015953705099467001917952585711755350859285972896 : Int) * 5 * 936235325256838324184813447385693772072450103530164009687302864376185970771 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH3)) = N3.frac (937810622225902889642609687015953705099467001917952585711755350859285972896) (4681176626284191620924067236928468860362250517650820048436514321880929853855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4681176626284191620924067236928468860362250517650820048436514321880929853855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4681176626284191620924067236928468860362250517650820048436514321880929853855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (937810622225902889642609687015953705099467001917952585711755350859285972896 : Int) * 4681176626284191620924067236928468860362250517650820048436514321880929853855 = (937810622225902889642609687015953705099467001917952585711755350859285972896 : Int) * 4681176626284191620924067236928468860362250517650820048436514321880929853855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH3)) = q11EdgeS001G000082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 2 3 q11EdgeS001G000082P02LogH3 q11EdgeS001G000082P02LogH2 q11EdgeS001G000082P02LogH3_exact hBridge32
theorem q11EdgeS001G000082P02LogH1_exact : hsum (q11EdgeS001G000082P02LogY ^ 2) 1 5 = q11EdgeS001G000082P02LogH1 := by
  have hBridge1 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt2 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge6 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge8 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogH1 = N3.frac (6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309) (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P02LogH2 = N3.frac (937810622225902889642609687015953705099467001917952585711755350859285972896) (4681176626284191620924067236928468860362250517650820048436514321880929853855) := rfl
  have hInt19 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4681176626284191620924067236928468860362250517650820048436514321880929853855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10342872998411186786569 : Int) * (937810622225902889642609687015953705099467001917952585711755350859285972896 : Int) * (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) = (9699656162243484989618065021277334881754533004965925315235690513095046213034319194296923070833824 : Int) * 4398765188897164809261321 * 4681176626284191620924067236928468860362250517650820048436514321880929853855 := rfl
  have hBridge23 : ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH2) = N3.frac (9699656162243484989618065021277334881754533004965925315235690513095046213034319194296923070833824) (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 + (9699656162243484989618065021277334881754533004965925315235690513095046213034319194296923070833824 : Int) * 3) * (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) = (6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309 : Int) * 3 * 20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH2)) = N3.frac (6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309) (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309 : Int) * 20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 = (6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309 : Int) * 20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH2)) = q11EdgeS001G000082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 1 4 q11EdgeS001G000082P02LogH2 q11EdgeS001G000082P02LogH1 q11EdgeS001G000082P02LogH2_exact hBridge32
theorem q11EdgeS001G000082P02LogH0_exact : hsum (q11EdgeS001G000082P02LogY ^ 2) 0 6 = q11EdgeS001G000082P02LogH0 := by
  have hBridge1 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt2 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge6 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge8 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P02LogH0 = N3.frac (90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876) (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P02LogH1 = N3.frac (6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309) (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455) := rfl
  have hInt19 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10342872998411186786569 : Int) * (6873498585088235095616581486899693766147449977194345037399264287888164042313317289835785409415581309 : Int) * (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) = (71091722920326604013617688432215723987666607905811438396768365818591025924618433132657031046648875489529443296726848638821 : Int) * 4398765188897164809261321 * 20591396786777974831880890265635249293797086332568137336252085792125206988300848911924465459034242455 := rfl
  have hBridge23 : ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH1) = N3.frac (71091722920326604013617688432215723987666607905811438396768365818591025924618433132657031046648875489529443296726848638821) (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 + (71091722920326604013617688432215723987666607905811438396768365818591025924618433132657031046648875489529443296726848638821 : Int) * 1) * (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) = (90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876 : Int) * 1 * 90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH1)) = N3.frac (90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876) (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876 : Int) * 90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 = (90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876 : Int) * 90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P02LogY ^ 2) * q11EdgeS001G000082P02LogH1)) = q11EdgeS001G000082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 0 5 q11EdgeS001G000082P02LogH1 q11EdgeS001G000082P02LogH0 q11EdgeS001G000082P02LogH1_exact hBridge32
theorem q11EdgeS001G000082P02LogP0_exact : (q11EdgeS001G000082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P02LogP0 := by
  have hBridge1 : q11EdgeS001G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P02LogP1_exact : (q11EdgeS001G000082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P02LogP1 := by
  have hBridge1 : q11EdgeS001G000082P02LogP1 = N3.frac (10342872998411186786569) (4398765188897164809261321) := rfl
  have hBridge2 : q11EdgeS001G000082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt4 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge8 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge10 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10342872998411186786569 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 1 * 4398765188897164809261321 := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogP0 * (q11EdgeS001G000082P02LogY ^ 2)) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10342872998411186786569 : Int) * 4398765188897164809261321 = (10342872998411186786569 : Int) * 4398765188897164809261321 := rfl
  have hBridge19 : (q11EdgeS001G000082P02LogP0 * (q11EdgeS001G000082P02LogY ^ 2)) = q11EdgeS001G000082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 0 q11EdgeS001G000082P02LogP0 q11EdgeS001G000082P02LogP1 q11EdgeS001G000082P02LogP0_exact hBridge19
theorem q11EdgeS001G000082P02LogP2_exact : (q11EdgeS001G000082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P02LogP2 := by
  have hBridge1 : q11EdgeS001G000082P02LogP2 = N3.frac (106975021861263213428046872901172940358791761) (19349135187053510006559622314363598491173666665041) := rfl
  have hBridge2 : q11EdgeS001G000082P02LogP1 = N3.frac (10342872998411186786569) (4398765188897164809261321) := rfl
  have hBridge3 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt4 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge8 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge10 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge9.trans hBridge8
  have hInt11 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19349135187053510006559622314363598491173666665041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10342872998411186786569 : Int) * (10342872998411186786569 : Int) * (19349135187053510006559622314363598491173666665041 : Int) = (106975021861263213428046872901172940358791761 : Int) * 4398765188897164809261321 * 4398765188897164809261321 := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogP1 * (q11EdgeS001G000082P02LogY ^ 2)) = N3.frac (106975021861263213428046872901172940358791761) (19349135187053510006559622314363598491173666665041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19349135187053510006559622314363598491173666665041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19349135187053510006559622314363598491173666665041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106975021861263213428046872901172940358791761 : Int) * 19349135187053510006559622314363598491173666665041 = (106975021861263213428046872901172940358791761 : Int) * 19349135187053510006559622314363598491173666665041 := rfl
  have hBridge19 : (q11EdgeS001G000082P02LogP1 * (q11EdgeS001G000082P02LogY ^ 2)) = q11EdgeS001G000082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 1 q11EdgeS001G000082P02LogP1 q11EdgeS001G000082P02LogP2 q11EdgeS001G000082P02LogP1_exact hBridge19
theorem q11EdgeS001G000082P02LogP3_exact : (q11EdgeS001G000082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P02LogP3 := by
  have hBridge1 : q11EdgeS001G000082P02LogP3 = N3.frac (1106429065113305707817938363676448931731354204408838152113022658009) (85112302296076211289528495216881252006586373048196728153391169488744179161) := rfl
  have hBridge2 : q11EdgeS001G000082P02LogP2 = N3.frac (106975021861263213428046872901172940358791761) (19349135187053510006559622314363598491173666665041) := rfl
  have hBridge3 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt4 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge8 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge10 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge9.trans hBridge8
  have hInt11 : (19349135187053510006559622314363598491173666665041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85112302296076211289528495216881252006586373048196728153391169488744179161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106975021861263213428046872901172940358791761 : Int) * (10342872998411186786569 : Int) * (85112302296076211289528495216881252006586373048196728153391169488744179161 : Int) = (1106429065113305707817938363676448931731354204408838152113022658009 : Int) * 19349135187053510006559622314363598491173666665041 * 4398765188897164809261321 := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogP2 * (q11EdgeS001G000082P02LogY ^ 2)) = N3.frac (1106429065113305707817938363676448931731354204408838152113022658009) (85112302296076211289528495216881252006586373048196728153391169488744179161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85112302296076211289528495216881252006586373048196728153391169488744179161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85112302296076211289528495216881252006586373048196728153391169488744179161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1106429065113305707817938363676448931731354204408838152113022658009 : Int) * 85112302296076211289528495216881252006586373048196728153391169488744179161 = (1106429065113305707817938363676448931731354204408838152113022658009 : Int) * 85112302296076211289528495216881252006586373048196728153391169488744179161 := rfl
  have hBridge19 : (q11EdgeS001G000082P02LogP2 * (q11EdgeS001G000082P02LogY ^ 2)) = q11EdgeS001G000082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 2 q11EdgeS001G000082P02LogP2 q11EdgeS001G000082P02LogP3 q11EdgeS001G000082P02LogP2_exact hBridge19
theorem q11EdgeS001G000082P02LogP4_exact : (q11EdgeS001G000082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P02LogP4 := by
  have hBridge1 : q11EdgeS001G000082P02LogP4 = N3.frac (11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121) (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681) := rfl
  have hBridge2 : q11EdgeS001G000082P02LogP3 = N3.frac (1106429065113305707817938363676448931731354204408838152113022658009) (85112302296076211289528495216881252006586373048196728153391169488744179161) := rfl
  have hBridge3 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt4 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge8 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge10 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge9.trans hBridge8
  have hInt11 : (85112302296076211289528495216881252006586373048196728153391169488744179161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1106429065113305707817938363676448931731354204408838152113022658009 : Int) * (10342872998411186786569 : Int) * (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 : Int) = (11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121 : Int) * 85112302296076211289528495216881252006586373048196728153391169488744179161 * 4398765188897164809261321 := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogP3 * (q11EdgeS001G000082P02LogY ^ 2)) = N3.frac (11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121) (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121 : Int) * 374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 = (11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121 : Int) * 374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 := rfl
  have hBridge19 : (q11EdgeS001G000082P02LogP3 * (q11EdgeS001G000082P02LogY ^ 2)) = q11EdgeS001G000082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 3 q11EdgeS001G000082P02LogP3 q11EdgeS001G000082P02LogP4 q11EdgeS001G000082P02LogP3_exact hBridge19
theorem q11EdgeS001G000082P02LogP5_exact : (q11EdgeS001G000082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P02LogP5 := by
  have hBridge1 : q11EdgeS001G000082P02LogP5 = N3.frac (118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849) (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601) := rfl
  have hBridge2 : q11EdgeS001G000082P02LogP4 = N3.frac (11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121) (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681) := rfl
  have hBridge3 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt4 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge8 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge10 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge9.trans hBridge8
  have hInt11 : (374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11443655302217742427759915239580031761184793899817593068935596425753636345026207761481121 : Int) * (10342872998411186786569 : Int) * (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 : Int) = (118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849 : Int) * 374389032486872269670561641193368168978128842410329769750037923493185581605469980216808462891531681 * 4398765188897164809261321 := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogP4 * (q11EdgeS001G000082P02LogY ^ 2)) = N3.frac (118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849) (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849 : Int) * 1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 = (118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849 : Int) * 1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 := rfl
  have hBridge19 : (q11EdgeS001G000082P02LogP4 * (q11EdgeS001G000082P02LogY ^ 2)) = q11EdgeS001G000082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 4 q11EdgeS001G000082P02LogP4 q11EdgeS001G000082P02LogP5 q11EdgeS001G000082P02LogP4_exact hBridge19
theorem q11EdgeS001G000082P02LogP6_exact : (q11EdgeS001G000082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P02LogP6 := by
  have hBridge1 : q11EdgeS001G000082P02LogP6 = N3.frac (1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081) (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921) := rfl
  have hBridge2 : q11EdgeS001G000082P02LogP5 = N3.frac (118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849) (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601) := rfl
  have hBridge3 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hInt4 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge8 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge10 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge9.trans hBridge8
  have hInt11 : (1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118360273428432897522919205006229343531131314335599033505898482682220311944806055581339043413202346959949863849 : Int) * (10342872998411186786569 : Int) * (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 : Int) = (1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081 : Int) * 1646849443208143471750030046874422554294850209399531454140510494273948628724044614684533896558229142281822240633091879410601 * 4398765188897164809261321 := rfl
  have hBridge15 : (q11EdgeS001G000082P02LogP5 * (q11EdgeS001G000082P02LogY ^ 2)) = N3.frac (1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081) (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081 : Int) * 7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 = (1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081 : Int) * 7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 := rfl
  have hBridge19 : (q11EdgeS001G000082P02LogP5 * (q11EdgeS001G000082P02LogY ^ 2)) = q11EdgeS001G000082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02LogY ^ 2) 5 q11EdgeS001G000082P02LogP5 q11EdgeS001G000082P02LogP6 q11EdgeS001G000082P02LogP5_exact hBridge19
def q11EdgeS001G000082P02LogPositive : QI := ⟨((708765848607 : Rat) / 549755813888), ((22148932769 : Rat) / 17179869184)⟩
theorem q11EdgeS001G000082P02LogPositive_exact : logPos q11EdgeS001G000082P02LogArgument q11EdgeS001G000082P02LogK = q11EdgeS001G000082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P02LogArgument q11EdgeS001G000082P02LogK q11EdgeS001G000082P02LogDown q11EdgeS001G000082P02LogUp q11EdgeS001G000082P02LogY q11EdgeS001G000082P02LogH0 q11EdgeS001G000082P02LogP6 q11EdgeS001G000082P02LogPositive
    q11EdgeS001G000082P02LogDown_exact q11EdgeS001G000082P02LogUp_exact q11EdgeS001G000082P02LogY_exact q11EdgeS001G000082P02LogH0_exact q11EdgeS001G000082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P02LogDown = N3.frac (997811711363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P02LogUp = N3.frac (249452927841) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G000082P02LogY = N3.frac (-101699916413) (2097323339139) := rfl
  have hBridge7 : q11EdgeS001G000082P02LogH0 = N3.frac (90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876) (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055) := rfl
  have hBridge8 : q11EdgeS001G000082P02LogP6 = N3.frac (1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081) (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997811711363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997811711362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097323339139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097323339138 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101699916413 : Int) * 1 < (0 : Int) * 2097323339139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101699916412 rfl
  have hBridge16 : q11EdgeS001G000082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082P02LogY) = N3.frac (101699916413) (2097323339139) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101699916413) (2097323339139))
  have hInt18 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101699916413 : Int) * (90647811099368217550265270266525456210204428124880041416124845550885765605747072240782021341749251700989752678116780216221876 : Int) * (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 : Int) = (-9218874811827161361970777612082493128514482097942766537671874942897617300215987559307004180209081005195955916734019442242456855862050788 : Int) * 2097323339139 * 90576719376447890946251652578093240486216761516974229977728077185067174579822453807649364310702602825500223234820053367583055 := rfl
  have hBridge22 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0) = N3.frac (-9218874811827161361970777612082493128514482097942766537671874942897617300215987559307004180209081005195955916734019442242456855862050788) (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9218874811827161361970777612082493128514482097942766537671874942897617300215987559307004180209081005195955916734019442242456855862050788 : Int) * (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 : Int) = (-18437749623654322723941555224164986257028964195885533075343749885795234600431975118614008360418162010391911833468038884484913711724101576 : Int) * 1 * 189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) = N3.frac (-18437749623654322723941555224164986257028964195885533075343749885795234600431975118614008360418162010391911833468038884484913711724101576) (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15193228394835647796035644992111988272716774398167227087725938570767467499367494973244780479212497127949011780008274387665959383385315138975159103466376218504019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101699916413 : Int) * (1224185276127503681733167651324450726938131624827917826357879100092059638302306484677804353685983119545463892953829239959419371844081 : Int) * (15193228394835647796035644992111988272716774398167227087725938570767467499367494973244780479212497127949011780008274387665959383385315138975159103466376218504019 : Int) = (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453 : Int) * 2097323339139 * 7244104002138659908241440336571026002363768948569671738094721216074876879216899367672383236234055877310045045497001512336613621773331081759666663921 := rfl
  have hBridge32 : ((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) = N3.frac (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453) (15193228394835647796035644992111988272716774398167227087725938570767467499367494973244780479212497127949011780008274387665959383385315138975159103466376218504019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097323339139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101699916413 : Int) * (-101699916413 : Int) * (4398765188897164809261321 : Int) = (10342872998411186786569 : Int) * 2097323339139 * 2097323339139 := rfl
  have hBridge37 : (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) = N3.frac (10342872998411186786569) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082P02LogY ^ 2) = (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogY) := pow_two q11EdgeS001G000082P02LogY
  have hBridge39 : (q11EdgeS001G000082P02LogY ^ 2) = N3.frac (10342872998411186786569) (4398765188897164809261321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4398765188897164809261321 - (10342872998411186786569 : Int) * 1) * (4398765188897164809261321 : Int) = (4388422315898753622474752 : Int) * 1 * 4398765188897164809261321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2)) = N3.frac (4388422315898753622474752) (4398765188897164809261321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15193228394835647796035644992111988272716774398167227087725938570767467499367494973244780479212497127949011780008274387665959383385315138975159103466376218504019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4398765188897164809261321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15157504362072935704216859582586647042021216655671169886940234818927578165301460391749446882560686466383239479193314079745314728999093487661078291671288620515328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4388422315898753622474752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453 : Int) * 4398765188897164809261321 * (15157504362072935704216859582586647042021216655671169886940234818927578165301460391749446882560686466383239479193314079745314728999093487661078291671288620515328 : Int) = (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453 : Int) * 15193228394835647796035644992111988272716774398167227087725938570767467499367494973244780479212497127949011780008274387665959383385315138975159103466376218504019 * (4388422315898753622474752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))) = N3.frac (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453) (15157504362072935704216859582586647042021216655671169886940234818927578165301460391749446882560686466383239479193314079745314728999093487661078291671288620515328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15157504362072935704216859582586647042021216655671169886940234818927578165301460391749446882560686466383239479193314079745314728999093487661078291671288620515328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453 : Int) * (7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 : Int) = (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453 : Int) * 1 * 15157504362072935704216859582586647042021216655671169886940234818927578165301460391749446882560686466383239479193314079745314728999093487661078291671288620515328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2)))) = N3.frac (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453) (7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G000082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G000082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G000082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((249452927841 : Int) * 1099511627776 - (997811711363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082P02LogUp - q11EdgeS001G000082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997811711363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997811711363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997811711363 : Int) = (1 : Int) * 1099511627776 * (997811711363 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082P02LogUp - q11EdgeS001G000082P02LogDown) / q11EdgeS001G000082P02LogDown) = N3.frac (1) (997811711363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (416831369957005731865963638521132793655583458030957171890856457520508399545790160773109789270418877825539085677816137192996155047475070910679653020960437064171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18437749623654322723941555224164986257028964195885533075343749885795234600431975118614008360418162010391911833468038884484913711724101576 : Int) * 7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 - (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453 : Int) * 189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645) * (416831369957005731865963638521132793655583458030957171890856457520508399545790160773109789270418877825539085677816137192996155047475070910679653020960437064171520 : Int) = (-40456315951699244823723975908064166357650899331883164310462323433208290590943367504371673009531112217763975354784184577923017823675634807505604745877359755784491 : Int) * 189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 * 7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) = N3.frac (-40456315951699244823723975908064166357650899331883164310462323433208290590943367504371673009531112217763975354784184577923017823675634807505604745877359755784491) (416831369957005731865963638521132793655583458030957171890856457520508399545790160773109789270418877825539085677816137192996155047475070910679653020960437064171520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (416831369957005731865963638521132793655583458030957171890856457520508399545790160773109789270418877825539085677816137192996155047475070910679653020960437064171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (39752137180042813479038585521806029668386789134116856755338330986071433977679267957030276228944671423486622398168195456790557389018542376583066274734538752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40456315951699244823723975908064166357650899331883164310462323433208290590943367504371673009531112217763975354784184577923017823675634807505604745877359755784491 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 416831369957005731865963638521132793655583458030957171890856457520508399545790160773109789270418877825539085677816137192996155047475070910679653020960437064171520) * (39752137180042813479038585521806029668386789134116856755338330986071433977679267957030276228944671423486622398168195456790557389018542376583066274734538752000000000000000000000 : Int) = (51249948669202497921019443242256170175867263404786306033802491527104743590442588704348901289419686004827752450787344978246483196931886291815674954908955048617098492188773508293 : Int) * 416831369957005731865963638521132793655583458030957171890856457520508399545790160773109789270418877825539085677816137192996155047475070910679653020960437064171520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) + ((q11EdgeS001G000082P02LogK : Rat) * L2.lo)) = N3.frac (51249948669202497921019443242256170175867263404786306033802491527104743590442588704348901289419686004827752450787344978246483196931886291815674954908955048617098492188773508293) (39752137180042813479038585521806029668386789134116856755338330986071433977679267957030276228944671423486622398168195456790557389018542376583066274734538752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18437749623654322723941555224164986257028964195885533075343749885795234600431975118614008360418162010391911833468038884484913711724101576 : Int) * 7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 + (124499540256192448762612905109412167672745073667391118449428952703322125820355582716840568006231971707502664466714013372148269628556003368801453 : Int) * 189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645) * (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 : Int) = (-13485438650566410376258182575631600823410445765514906769501406673395087051252856712979277590139004455100498223089098917543308828378054623731981868238996395874887 : Int) * 189968667530867852592226642360883453098237082170131227044701964442739010257773488113627749576613478033156624332842706422697474690514689645 * 7578752181036467852108429791293323521010608327835584943470117409463789082650730195874723441280343233191619739596657039872657364499546743830539145835644310257664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) = N3.frac (-13485438650566410376258182575631600823410445765514906769501406673395087051252856712979277590139004455100498223089098917543308828378054623731981868238996395874887) (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997811711363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13485438650566410376258182575631600823410445765514906769501406673395087051252856712979277590139004455100498223089098917543308828378054623731981868238996395874887 : Int) * 997811711363 + (1 : Int) * 138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840) * (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 : Int) = (-13485438650427161870349314394745181665606092458084595833066176238718121390692042818370971130623462965376827569719887678263468018940595030192133622746454128155207 : Int) * 138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 * 997811711363 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) + ((q11EdgeS001G000082P02LogUp - q11EdgeS001G000082P02LogDown) / q11EdgeS001G000082P02LogDown)) = N3.frac (-13485438650427161870349314394745181665606092458084595833066176238718121390692042818370971130623462965376827569719887678263468018940595030192133622746454128155207) (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13250712393347604493012861840602009889462263044705618918446110328690477992559755985676758742981557141162207466056065152263519129672847458861022091578179584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13485438650427161870349314394745181665606092458084595833066176238718121390692042818370971130623462965376827569719887678263468018940595030192133622746454128155207 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840) * (13250712393347604493012861840602009889462263044705618918446110328690477992559755985676758742981557141162207466056065152263519129672847458861022091578179584000000000000000000000 : Int) = (17083316223080779514752023462793435789994127437402207017122261530188550215198778498866186510763094277863895599445764852456459540852545992361206309093445841589846801487454559849 : Int) * 138943789985668577288654546173710931218527819343652390630285485840169466515263386924369929756806292608513028559272045730998718349158356970226551006986812354723840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) + ((q11EdgeS001G000082P02LogUp - q11EdgeS001G000082P02LogDown) / q11EdgeS001G000082P02LogDown)) + ((q11EdgeS001G000082P02LogK : Rat) * L2.hi)) = N3.frac (17083316223080779514752023462793435789994127437402207017122261530188550215198778498866186510763094277863895599445764852456459540852545992361206309093445841589846801487454559849) (13250712393347604493012861840602009889462263044705618918446110328690477992559755985676758742981557141162207466056065152263519129672847458861022091578179584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39752137180042813479038585521806029668386789134116856755338330986071433977679267957030276228944671423486622398168195456790557389018542376583066274734538752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417531697214 : Int) * 39752137180042813479038585521806029668386789134116856755338330986071433977679267957030276228944671423486622398168195456790557389018542376583066274734538752000000000000000000000 ≤ (51249948669202497921019443242256170175867263404786306033802491527104743590442588704348901289419686004827752450787344978246483196931886291815674954908955048617098492188773508293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442168780141776918735734520316176006545909258602460375458648956193682523717380967804530550411102165058019353047233021487844918218249747365442956185743964593581176222665146368 rfl
  have hInt115 : (51249948669202497921019443242256170175867263404786306033802491527104743590442588704348901289419686004827752450787344978246483196931886291815674954908955048617098492188773508293 : Int) * 1099511627776 < ((1417531697214 : Int)+1) * 39752137180042813479038585521806029668386789134116856755338330986071433977679267957030276228944671423486622398168195456790557389018542376583066274734538752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38309968399901036560302851001489853661840879875514396379879682029877751453961886989225745678533569258428603045120962435302712470800292629217623318548794787406418823777334853631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) + ((q11EdgeS001G000082P02LogK : Rat) * L2.lo))) = N3.frac (1417531697214) 1099511627776 := root129_rdn_cert (1417531697214 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13250712393347604493012861840602009889462263044705618918446110328690477992559755985676758742981557141162207466056065152263519129672847458861022091578179584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417531697216 : Int)-1) * 13250712393347604493012861840602009889462263044705618918446110328690477992559755985676758742981557141162207466056065152263519129672847458861022091578179584000000000000000000000 < (17083316223080779514752023462793435789994127437402207017122261530188550215198778498866186510763094277863895599445764852456459540852545992361206309093445841589846801487454559849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1831753368871068832878881554523274722554776699099833520242634107886998012599449536006869605515807752737658721006631114897288793910674381869564611768037897938301142407602765823 rfl
  have hInt119 : (17083316223080779514752023462793435789994127437402207017122261530188550215198778498866186510763094277863895599445764852456459540852545992361206309093445841589846801487454559849 : Int) * 1099511627776 ≤ (1417531697216 : Int) * 13250712393347604493012861840602009889462263044705618918446110328690477992559755985676758742981557141162207466056065152263519129672847458861022091578179584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11418959024476535660133980286078735166907486345605785398203476220803479979960306449669889137465749388424548745049434037366230335762173076991457479810141686061698857592397234176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) + ((q11EdgeS001G000082P02LogUp - q11EdgeS001G000082P02LogDown) / q11EdgeS001G000082P02LogDown)) + ((q11EdgeS001G000082P02LogK : Rat) * L2.hi))) = N3.frac (1417531697216) 1099511627776 := root129_rup_cert (1417531697216 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082P02LogPositive.lo = N3.frac (708765848607) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G000082P02LogPositive.hi = N3.frac (22148932769) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417531697214 : Int) * 549755813888 = (708765848607 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) + ((q11EdgeS001G000082P02LogK : Rat) * L2.lo))) = q11EdgeS001G000082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417531697216 : Int) * 17179869184 = (22148932769 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082P02LogY * q11EdgeS001G000082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P02LogY) * q11EdgeS001G000082P02LogP6) / ((1 : Rat) - (q11EdgeS001G000082P02LogY ^ 2))))) + ((q11EdgeS001G000082P02LogUp - q11EdgeS001G000082P02LogDown) / q11EdgeS001G000082P02LogDown)) + ((q11EdgeS001G000082P02LogK : Rat) * L2.hi))) = q11EdgeS001G000082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082P02LogValue : QI := ⟨((708765848607 : Rat) / 549755813888), ((22148932769 : Rat) / 17179869184)⟩
theorem q11EdgeS001G000082P02LogValue_exact : logI q11EdgeS001G000082P02LogArgument = q11EdgeS001G000082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P02LogArgument q11EdgeS001G000082P02LogK q11EdgeS001G000082P02LogPositive q11EdgeS001G000082P02LogValue q11EdgeS001G000082P02LogK_exact q11EdgeS001G000082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P02LogArgument = N3.frac (5682861067659077448551750721939361751121481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (5682861067659077448551750721939361751121481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5682861067659077448551750721939361751121480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P02LogPositive.lo = N3.frac (708765848607) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G000082P02LogPositive.hi = N3.frac (22148932769) (17179869184) := rfl
  have hBridge11 : q11EdgeS001G000082P02LogValue.lo = N3.frac (708765848607) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G000082P02LogValue.hi = N3.frac (22148932769) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (708765848607 : Int) * 549755813888 = (708765848607 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G000082P02LogPositive.lo = q11EdgeS001G000082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22148932769 : Int) * 17179869184 = (22148932769 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS001G000082P02LogPositive.hi = q11EdgeS001G000082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P02AtanMagnitude : Rat := ((2382215259058374998941 : Rat) / 88946765925000000000)
def q11EdgeS001G000082P02AtanReduced : Rat := ((88946765925000000000 : Rat) / 2382215259058374998941)
def q11EdgeS001G000082P02AtanRatio : Rat := ((88946765925000000000 : Rat) / 2382215259058374998941)
def q11EdgeS001G000082P02AtanDown : Rat := ((41053386345 : Rat) / 1099511627776)
def q11EdgeS001G000082P02AtanUp : Rat := ((20526693173 : Rat) / 549755813888)
def q11EdgeS001G000082P02AtanIndex : Nat := 0
theorem q11EdgeS001G000082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P02AtanArgument = q11EdgeS001G000082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P02AtanArgument = N3.frac (2382215259058374998941) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (2382215259058374998941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382215259058374998941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P02AtanMagnitude = N3.frac (2382215259058374998941) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382215259058374998941 : Int) * 88946765925000000000 = (2382215259058374998941 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082P02AtanArgument = q11EdgeS001G000082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P02AtanMagnitude = q11EdgeS001G000082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P02AtanMagnitude = N3.frac (2382215259058374998941) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (2382215259058374998941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293268493133374998940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (2382215259058374998941 : Int) = (88946765925000000000 : Int) * 1 * (2382215259058374998941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P02AtanMagnitude) = N3.frac (88946765925000000000) (2382215259058374998941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P02AtanReduced = N3.frac (88946765925000000000) (2382215259058374998941) := rfl
  have hInt14 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 2382215259058374998941 = (88946765925000000000 : Int) * 2382215259058374998941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P02AtanMagnitude) = q11EdgeS001G000082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P02AtanIndex_exact : atIdx q11EdgeS001G000082P02AtanReduced = q11EdgeS001G000082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P02AtanReduced = N3.frac (88946765925000000000) (2382215259058374998941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382215259058374998941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382215259058374998940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (88946765925000000000 : Int) * 8 < (1 : Int) * 2382215259058374998941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1670641131658374998940 rfl
  have hBridge13 : q11EdgeS001G000082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P02AtanIndex]
theorem q11EdgeS001G000082P02AtanRatio_exact : (q11EdgeS001G000082P02AtanReduced - (q11EdgeS001G000082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P02AtanReduced * ((q11EdgeS001G000082P02AtanIndex : Rat) / 4)) = q11EdgeS001G000082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P02AtanReduced = N3.frac (88946765925000000000) (2382215259058374998941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 1 - (0 : Int) * 2382215259058374998941) * (2382215259058374998941 : Int) = (88946765925000000000 : Int) * 2382215259058374998941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P02AtanReduced - ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (88946765925000000000) (2382215259058374998941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382215259058374998941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P02AtanReduced * ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P02AtanReduced * ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (88946765925000000000 : Int) * 1 * (2382215259058374998941 : Int) = (88946765925000000000 : Int) * 2382215259058374998941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P02AtanReduced - ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P02AtanReduced * ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (88946765925000000000) (2382215259058374998941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P02AtanRatio = N3.frac (88946765925000000000) (2382215259058374998941) := rfl
  have hInt35 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382215259058374998941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (88946765925000000000 : Int) * 2382215259058374998941 = (88946765925000000000 : Int) * 2382215259058374998941 := rfl
  have hBridge38 : ((q11EdgeS001G000082P02AtanReduced - ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P02AtanReduced * ((q11EdgeS001G000082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P02AtanDown_exact : rdn q11EdgeS001G000082P02AtanRatio = q11EdgeS001G000082P02AtanDown := by
  have hBridge1 : q11EdgeS001G000082P02AtanRatio = N3.frac (88946765925000000000) (2382215259058374998941) := rfl
  have hInt2 : 0 < (2382215259058374998941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41053386345 : Int) * 2382215259058374998941 ≤ (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529870593386161139355 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 < ((41053386345 : Int)+1) * 2382215259058374998941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852344665672213859585 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P02AtanRatio) = N3.frac (41053386345) 1099511627776 := root129_rdn_cert (41053386345 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41053386345 : Int) * 1099511627776 = (41053386345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P02AtanRatio) = q11EdgeS001G000082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P02AtanUp_exact : rup q11EdgeS001G000082P02AtanRatio = q11EdgeS001G000082P02AtanUp := by
  have hBridge1 : q11EdgeS001G000082P02AtanRatio = N3.frac (88946765925000000000) (2382215259058374998941) := rfl
  have hInt2 : 0 < (2382215259058374998941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41053386346 : Int)-1) * 2382215259058374998941 < (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529870593386161139354 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 ≤ (41053386346 : Int) * 2382215259058374998941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1852344665672213859586 rfl
  have hBridge5 : (rup q11EdgeS001G000082P02AtanRatio) = N3.frac (41053386346) 1099511627776 := root129_rup_cert (41053386346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P02AtanUp = N3.frac (20526693173) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41053386346 : Int) * 549755813888 = (20526693173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P02AtanRatio) = q11EdgeS001G000082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P02AtanH0 : Rat := ((198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G000082P02AtanH1 : Rat := ((164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G000082P02AtanH2 : Rat := ((135911895465422383568043448368979241835316904357215506147052348574106988877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G000082P02AtanH3 : Rat := ((16059105949413977744355425470483729573030835431911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G000082P02AtanH4 : Rat := ((13283015590987394429636711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G000082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P02AtanP1 : Rat := ((1685380530391832459025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G000082P02AtanP2 : Rat := ((2840507532223854495079048242445578303950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G000082P02AtanP3 : Rat := ((4787336091241435018789516052319120492662860782906412265935640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G000082P02AtanP4 : Rat := ((8068483040620451782738297771083150178727904954276382256018567147054015558482437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G000082P02AtanP5 : Rat := ((13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G000082P02AtanP6 : Rat := ((22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G000082P02AtanH6_exact : hsum (-q11EdgeS001G000082P02AtanDown ^ 2) 6 0 = q11EdgeS001G000082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge8 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (-1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P02AtanH5_exact : hsum (-q11EdgeS001G000082P02AtanDown ^ 2) 5 1 = q11EdgeS001G000082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge8 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (-1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1685380530391832459025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH6)) = q11EdgeS001G000082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P02AtanDown ^ 2) 5 0 q11EdgeS001G000082P02AtanH6 q11EdgeS001G000082P02AtanH5 q11EdgeS001G000082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db6e566229b14b58 : q11EdgeS001G000082P02AtanH4 = N3.frac (13283015590987394429636711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanH4_exact : hsum (-q11EdgeS001G000082P02AtanDown ^ 2) 4 2 = q11EdgeS001G000082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge8 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (-1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P02AtanH4 = N3.frac (13283015590987394429636711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db6e566229b14b58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1685380530391832459025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1685380530391832459025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH5) = N3.frac (-1685380530391832459025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1685380530391832459025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283015590987394429636711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH5)) = N3.frac (13283015590987394429636711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283015590987394429636711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283015590987394429636711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH5)) = q11EdgeS001G000082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P02AtanDown ^ 2) 4 1 q11EdgeS001G000082P02AtanH5 q11EdgeS001G000082P02AtanH4 q11EdgeS001G000082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a050e59e44a67cdb : q11EdgeS001G000082P02AtanH3 = N3.frac (16059105949413977744355425470483729573030835431911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanH3_exact : hsum (-q11EdgeS001G000082P02AtanDown ^ 2) 3 3 = q11EdgeS001G000082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge8 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (-1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P02AtanH3 = N3.frac (16059105949413977744355425470483729573030835431911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a050e59e44a67cdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P02AtanH4 = N3.frac (13283015590987394429636711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db6e566229b14b58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1685380530391832459025 : Int) * (13283015590987394429636711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2487437317993479412158241342197663312060362975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH4) = N3.frac (-2487437317993479412158241342197663312060362975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2487437317993479412158241342197663312060362975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16059105949413977744355425470483729573030835431911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH4)) = N3.frac (16059105949413977744355425470483729573030835431911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16059105949413977744355425470483729573030835431911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16059105949413977744355425470483729573030835431911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH4)) = q11EdgeS001G000082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P02AtanDown ^ 2) 3 2 q11EdgeS001G000082P02AtanH4 q11EdgeS001G000082P02AtanH3 q11EdgeS001G000082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4f964bedf3b2ef3 : q11EdgeS001G000082P02AtanH2 = N3.frac (135911895465422383568043448368979241835316904357215506147052348574106988877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanH2_exact : hsum (-q11EdgeS001G000082P02AtanDown ^ 2) 2 4 = q11EdgeS001G000082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge8 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (-1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P02AtanH2 = N3.frac (135911895465422383568043448368979241835316904357215506147052348574106988877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4f964bedf3b2ef3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P02AtanH3 = N3.frac (16059105949413977744355425470483729573030835431911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a050e59e44a67cdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1685380530391832459025 : Int) * (16059105949413977744355425470483729573030835431911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-27065704502641961974091837645096776679871140441430725662265785084946775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH3) = N3.frac (-27065704502641961974091837645096776679871140441430725662265785084946775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-27065704502641961974091837645096776679871140441430725662265785084946775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135911895465422383568043448368979241835316904357215506147052348574106988877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH3)) = N3.frac (135911895465422383568043448368979241835316904357215506147052348574106988877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135911895465422383568043448368979241835316904357215506147052348574106988877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135911895465422383568043448368979241835316904357215506147052348574106988877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH3)) = q11EdgeS001G000082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P02AtanDown ^ 2) 2 3 q11EdgeS001G000082P02AtanH3 q11EdgeS001G000082P02AtanH2 q11EdgeS001G000082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c42fe98fb971407c : q11EdgeS001G000082P02AtanH1 = N3.frac (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanH1_exact : hsum (-q11EdgeS001G000082P02AtanDown ^ 2) 1 5 = q11EdgeS001G000082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge8 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (-1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P02AtanH1 = N3.frac (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c42fe98fb971407c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P02AtanH2 = N3.frac (135911895465422383568043448368979241835316904357215506147052348574106988877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4f964bedf3b2ef3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1685380530391832459025 : Int) * (135911895465422383568043448368979241835316904357215506147052348574106988877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-45812652493214573140547511497776217589172467768207111159755166790606541237483231741022646652985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH2) = N3.frac (-45812652493214573140547511497776217589172467768207111159755166790606541237483231741022646652985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-45812652493214573140547511497776217589172467768207111159755166790606541237483231741022646652985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH2)) = N3.frac (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH2)) = q11EdgeS001G000082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P02AtanDown ^ 2) 1 4 q11EdgeS001G000082P02AtanH2 q11EdgeS001G000082P02AtanH1 q11EdgeS001G000082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e85b31eb9a0f410 : q11EdgeS001G000082P02AtanH0 = N3.frac (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanH0_exact : hsum (-q11EdgeS001G000082P02AtanDown ^ 2) 0 6 = q11EdgeS001G000082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge8 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (-1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P02AtanH0 = N3.frac (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e85b31eb9a0f410
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P02AtanH1 = N3.frac (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c42fe98fb971407c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1685380530391832459025 : Int) * (164333563808430432624995028840562184171640730818157641952442938301939099261396872656545012754157397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-92321529644210841804347484465256122428718580387764260147561774372133545920580274989205679811305790022447296886134385975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH1) = N3.frac (-92321529644210841804347484465256122428718580387764260147561774372133545920580274989205679811305790022447296886134385975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-92321529644210841804347484465256122428718580387764260147561774372133545920580274989205679811305790022447296886134385975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH1)) = N3.frac (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P02AtanDown ^ 2)) * q11EdgeS001G000082P02AtanH1)) = q11EdgeS001G000082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P02AtanDown ^ 2) 0 5 q11EdgeS001G000082P02AtanH1 q11EdgeS001G000082P02AtanH0 q11EdgeS001G000082P02AtanH1_exact hBridge33
theorem q11EdgeS001G000082P02AtanP0_exact : (q11EdgeS001G000082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d24b8fbf4f8e0939 : q11EdgeS001G000082P02AtanP1 = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanP1_exact : (q11EdgeS001G000082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P02AtanP1 = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d24b8fbf4f8e0939
  have hBridge2 : q11EdgeS001G000082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge10 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1685380530391832459025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02AtanP0 * (q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1685380530391832459025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1685380530391832459025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P02AtanP0 * (q11EdgeS001G000082P02AtanDown ^ 2)) = q11EdgeS001G000082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02AtanDown ^ 2) 0 q11EdgeS001G000082P02AtanP0 q11EdgeS001G000082P02AtanP1 q11EdgeS001G000082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f47c82db5ec28e05 : q11EdgeS001G000082P02AtanP2 = N3.frac (2840507532223854495079048242445578303950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanP2_exact : (q11EdgeS001G000082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P02AtanP2 = N3.frac (2840507532223854495079048242445578303950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f47c82db5ec28e05
  have hBridge2 : q11EdgeS001G000082P02AtanP1 = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d24b8fbf4f8e0939
  have hBridge3 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge10 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1685380530391832459025 : Int) * (1685380530391832459025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2840507532223854495079048242445578303950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02AtanP1 * (q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (2840507532223854495079048242445578303950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2840507532223854495079048242445578303950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2840507532223854495079048242445578303950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P02AtanP1 * (q11EdgeS001G000082P02AtanDown ^ 2)) = q11EdgeS001G000082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02AtanDown ^ 2) 1 q11EdgeS001G000082P02AtanP1 q11EdgeS001G000082P02AtanP2 q11EdgeS001G000082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b53e5ee7b35f3705 : q11EdgeS001G000082P02AtanP3 = N3.frac (4787336091241435018789516052319120492662860782906412265935640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanP3_exact : (q11EdgeS001G000082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P02AtanP3 = N3.frac (4787336091241435018789516052319120492662860782906412265935640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b53e5ee7b35f3705
  have hBridge2 : q11EdgeS001G000082P02AtanP2 = N3.frac (2840507532223854495079048242445578303950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f47c82db5ec28e05
  have hBridge3 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge10 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2840507532223854495079048242445578303950625 : Int) * (1685380530391832459025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4787336091241435018789516052319120492662860782906412265935640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02AtanP2 * (q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (4787336091241435018789516052319120492662860782906412265935640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4787336091241435018789516052319120492662860782906412265935640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4787336091241435018789516052319120492662860782906412265935640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P02AtanP2 * (q11EdgeS001G000082P02AtanDown ^ 2)) = q11EdgeS001G000082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02AtanDown ^ 2) 2 q11EdgeS001G000082P02AtanP2 q11EdgeS001G000082P02AtanP3 q11EdgeS001G000082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3786e87dfaabeb70 : q11EdgeS001G000082P02AtanP4 = N3.frac (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanP4_exact : (q11EdgeS001G000082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P02AtanP4 = N3.frac (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3786e87dfaabeb70
  have hBridge2 : q11EdgeS001G000082P02AtanP3 = N3.frac (4787336091241435018789516052319120492662860782906412265935640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b53e5ee7b35f3705
  have hBridge3 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge10 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4787336091241435018789516052319120492662860782906412265935640625 : Int) * (1685380530391832459025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02AtanP3 * (q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P02AtanP3 * (q11EdgeS001G000082P02AtanDown ^ 2)) = q11EdgeS001G000082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02AtanDown ^ 2) 3 q11EdgeS001G000082P02AtanP3 q11EdgeS001G000082P02AtanP4 q11EdgeS001G000082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e7fbf8d5955620d7 : q11EdgeS001G000082P02AtanP5 = N3.frac (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanP5_exact : (q11EdgeS001G000082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P02AtanP5 = N3.frac (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7fbf8d5955620d7
  have hBridge2 : q11EdgeS001G000082P02AtanP4 = N3.frac (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3786e87dfaabeb70
  have hBridge3 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge10 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8068483040620451782738297771083150178727904954276382256018567147054015558482437890625 : Int) * (1685380530391832459025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02AtanP4 * (q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P02AtanP4 * (q11EdgeS001G000082P02AtanDown ^ 2)) = q11EdgeS001G000082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02AtanDown ^ 2) 4 q11EdgeS001G000082P02AtanP4 q11EdgeS001G000082P02AtanP5 q11EdgeS001G000082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb8a76bf13397780 : q11EdgeS001G000082P02AtanP6 = N3.frac (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanP6_exact : (q11EdgeS001G000082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P02AtanP6 = N3.frac (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cb8a76bf13397780
  have hBridge2 : q11EdgeS001G000082P02AtanP5 = N3.frac (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7fbf8d5955620d7
  have hBridge3 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41053386345 : Int) * (41053386345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685380530391832459025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P02AtanDown ^ 2) = (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanDown) := pow_two q11EdgeS001G000082P02AtanDown
  have hBridge10 : (q11EdgeS001G000082P02AtanDown ^ 2) = N3.frac (1685380530391832459025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13598464226458402104838737732462730585980218449902278137751763436999116951870630868574426867210427744140625 : Int) * (1685380530391832459025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P02AtanP5 * (q11EdgeS001G000082P02AtanDown ^ 2)) = N3.frac (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P02AtanP5 * (q11EdgeS001G000082P02AtanDown ^ 2)) = q11EdgeS001G000082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P02AtanDown ^ 2) 5 q11EdgeS001G000082P02AtanP5 q11EdgeS001G000082P02AtanP6 q11EdgeS001G000082P02AtanP5_exact hBridge19
def q11EdgeS001G000082P02AtanSeries : QI := ⟨((128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Rat) / (1001 * 2 ^ 520)), ((128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G000082P02AtanShifted : QI := ⟨((128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Rat) / (1001 * 2 ^ 520)), ((128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G000082P02AtanPositive : QI := ⟨((502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G000082P02AtanValue : QI := ⟨((210759312699 : Rat) / 137438953472), ((843037250797 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_13eba054cf0a7295 : q11EdgeS001G000082P02AtanSeries.lo = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfcd87add6dcc7d9 : q11EdgeS001G000082P02AtanSeries.hi = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanSeries_exact : atser q11EdgeS001G000082P02AtanRatio = q11EdgeS001G000082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P02AtanRatio q11EdgeS001G000082P02AtanDown q11EdgeS001G000082P02AtanUp q11EdgeS001G000082P02AtanH0 q11EdgeS001G000082P02AtanP6 q11EdgeS001G000082P02AtanSeries
    q11EdgeS001G000082P02AtanDown_exact q11EdgeS001G000082P02AtanUp_exact q11EdgeS001G000082P02AtanH0_exact q11EdgeS001G000082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P02AtanDown = N3.frac (41053386345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P02AtanUp = N3.frac (20526693173) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082P02AtanH0 = N3.frac (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8e85b31eb9a0f410
  have hBridge7 : q11EdgeS001G000082P02AtanP6 = N3.frac (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cb8a76bf13397780
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41053386345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41053386345 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (41053386345 : Int) * (198740919083047750561701428759766658200958627467462446227813208679257733349376191711493486522759307230542096945015422603977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (8158987733676742443892719515413194811173517182782664721769203540403674915020931663076728879169888475179996689670162366144513714494065 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanH0) = N3.frac (8158987733676742443892719515413194811173517182782664721769203540403674915020931663076728879169888475179996689670162366144513714494065) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41053386345 : Int) * (22918586850502821439222917527680233537034475435282788161243363483548964490425158006717359764816939608555520002139954629150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (940885600455129086056967369841928859015702185629076346712315956657400690950110064957437875643388159950562830030226784151282185435791015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanP6) = N3.frac (940885600455129086056967369841928859015702185629076346712315956657400690950110064957437875643388159950562830030226784151282185435791015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (940885600455129086056967369841928859015702185629076346712315956657400690950110064957437875643388159950562830030226784151282185435791015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (940885600455129086056967369841928859015702185629076346712315956657400690950110064957437875643388159950562830030226784151282185435791015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanP6) / (13 : Rat)) = N3.frac (940885600455129086056967369841928859015702185629076346712315956657400690950110064957437875643388159950562830030226784151282185435791015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((8158987733676742443892719515413194811173517182782664721769203540403674915020931663076728879169888475179996689670162366144513714494065 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (940885600455129086056967369841928859015702185629076346712315956657400690950110064957437875643388159950562830030226784151282185435791015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanH0) - ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanP6) / (13 : Rat))) = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((8158987733676742443892719515413194811173517182782664721769203540403674915020931663076728879169888475179996689670162366144513714494065 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (940885600455129086056967369841928859015702185629076346712315956657400690950110064957437875643388159950562830030226784151282185435791015625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (128226942131091201358942212253577875774541122220926105809332424865094432063188566876799950412849326947169103018671945131862783811156028394176935782641229193845 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanH0) + ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanP6) / (13 : Rat))) = N3.frac (128226942131091201358942212253577875774541122220926105809332424865094432063188566876799950412849326947169103018671945131862783811156028394176935782641229193845) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20526693173 : Int) * 1099511627776 - (41053386345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G000082P02AtanUp - q11EdgeS001G000082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((128226942131091201358942212253577875774541122220926105809332424865094432063188566876799950412849326947169103018671945131862783811156028394176935782641229193845 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanH0) + ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P02AtanUp - q11EdgeS001G000082P02AtanDown)) = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P02AtanSeries.lo = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13eba054cf0a7295
  have hBridge52 : q11EdgeS001G000082P02AtanSeries.hi = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfcd87add6dcc7d9
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanH0) - ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanP6) / (13 : Rat))) = q11EdgeS001G000082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanH0) + ((q11EdgeS001G000082P02AtanDown * q11EdgeS001G000082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P02AtanUp - q11EdgeS001G000082P02AtanDown)) = q11EdgeS001G000082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3662b9b6805cb34e : q11EdgeS001G000082P02AtanShifted.lo = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62a8e4ed4cab4340 : q11EdgeS001G000082P02AtanShifted.hi = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanShifted_exact : atanS q11EdgeS001G000082P02AtanReduced = q11EdgeS001G000082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P02AtanReduced q11EdgeS001G000082P02AtanRatio q11EdgeS001G000082P02AtanIndex q11EdgeS001G000082P02AtanSeries q11EdgeS001G000082P02AtanShifted
    q11EdgeS001G000082P02AtanIndex_exact q11EdgeS001G000082P02AtanRatio_exact q11EdgeS001G000082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P02AtanSeries.lo = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13eba054cf0a7295
  have hBridge5 : q11EdgeS001G000082P02AtanSeries.hi = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfcd87add6dcc7d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P02AtanSeries.lo) = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P02AtanSeries.hi) = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P02AtanShifted.lo = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3662b9b6805cb34e
  have hBridge17 : q11EdgeS001G000082P02AtanShifted.hi = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62a8e4ed4cab4340
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P02AtanSeries.lo) = q11EdgeS001G000082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P02AtanSeries.hi) = q11EdgeS001G000082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_38fe53dc70d74baa : q11EdgeS001G000082P02AtanPositive.lo = N3.frac (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80fe07634f58188f : q11EdgeS001G000082P02AtanPositive.hi = N3.frac (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P02AtanPositive_exact : atanP q11EdgeS001G000082P02AtanMagnitude = q11EdgeS001G000082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P02AtanMagnitude q11EdgeS001G000082P02AtanReduced q11EdgeS001G000082P02AtanShifted q11EdgeS001G000082P02AtanPositive
    q11EdgeS001G000082P02AtanReduced_exact q11EdgeS001G000082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P02AtanMagnitude = N3.frac (2382215259058374998941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (2382215259058374998941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293268493133374998940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082P02AtanShifted.lo = N3.frac (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3662b9b6805cb34e
  have hBridge24 : q11EdgeS001G000082P02AtanShifted.hi = N3.frac (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62a8e4ed4cab4340
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (128226942134216071657808520477190854601564081692980452550140060987104448179773563987358535798589753356335658481802931889915311840674371817831903356232825660021 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P02AtanShifted.hi) = N3.frac (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (128226942131091201214045829783487996521768147265269061520914288278216674669491909551560244006532376943723670169590168499476107986501103634879479225529412787595 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P02AtanShifted.lo) = N3.frac (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P02AtanPositive.lo = N3.frac (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38fe53dc70d74baa
  have hBridge46 : q11EdgeS001G000082P02AtanPositive.hi = N3.frac (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80fe07634f58188f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P02AtanShifted.hi) = q11EdgeS001G000082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P02AtanShifted.lo) = q11EdgeS001G000082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P02AtanValue_exact : atanI q11EdgeS001G000082P02AtanArgument = q11EdgeS001G000082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P02AtanArgument q11EdgeS001G000082P02AtanMagnitude q11EdgeS001G000082P02AtanPositive q11EdgeS001G000082P02AtanValue
    q11EdgeS001G000082P02AtanMagnitude_exact q11EdgeS001G000082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P02AtanArgument = N3.frac (2382215259058374998941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (2382215259058374998941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382215259058374998941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P02AtanPositive.lo = N3.frac (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38fe53dc70d74baa
  have hBridge10 : q11EdgeS001G000082P02AtanPositive.hi = N3.frac (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80fe07634f58188f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1686074501592 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122927195737665255287954329873229187402886126963439791543448728372371952331049172309470407987470545513761749890719300963539154619398989642310102757970180088901416527748661248 rfl
  have hInt13 : (502468503160650925241750022247849129712130198471982146070016415204601207060440840872501970484451785392103898288502409464935336781541387102198191318579788805645928768434624923 : Int) * 1099511627776 < ((1686074501592 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 204739204112738545900365958779213487733999741845470993883828737574051040689058750634344928254352460617042007190449462144483492760844138202328082853726357511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P02AtanPositive.lo) = N3.frac (1686074501592) 1099511627776 := root129_rdn_cert (1686074501592 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1686074501594 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122927212732517253118746684286136304590657350432100116683729281951201098751883978081354367944494255745636950501696732532537159467240560053938020353449189567319828135344603135 rfl
  have hInt17 : (502468503160948936111819702160242671896152924643228920510347162288980059456193871577230107844882503879180533059178836678057693947205149102300265169752493862176591925497013861 : Int) * 1099511627776 ≤ (1686074501594 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204739187117886548069573604366306370546228518376810668743548183995221894268223944862460968297328750385166806579472030575485487913002567790700165258247348032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G000082P02AtanPositive.hi) = N3.frac (1686074501594) 1099511627776 := root129_rup_cert (1686074501594 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P02AtanValue.lo = N3.frac (210759312699) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G000082P02AtanValue.hi = N3.frac (843037250797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686074501592 : Int) * 137438953472 = (210759312699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P02AtanPositive.lo) = q11EdgeS001G000082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686074501594 : Int) * 549755813888 = (843037250797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P02AtanPositive.hi) = q11EdgeS001G000082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P02 : EV := ⟨⟨((-624093161209 : Rat) / 1099511627776), ((-312046580603 : Rat) / 549755813888)⟩, ⟨((708765848607 : Rat) / 1099511627776), ((22148932769 : Rat) / 34359738368)⟩, ⟨((210759312699 : Rat) / 137438953472), ((843037250797 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G000082P02AtU_exact : edge q11EdgeS001G000082P02U q11EdgeS001G000082Y = q11EdgeS001G000082P02 := by
  refine q11Edge082_exact q11EdgeS001G000082P02U q11EdgeS001G000082Y q11EdgeS001G000082P02LogArgument q11EdgeS001G000082P02AtanArgument q11EdgeS001G000082P02LogValue q11EdgeS001G000082P02AtanValue q11EdgeS001G000082P02
    q11EdgeS001G000082P02LogArgument_exact q11EdgeS001G000082P02AtanArgument_exact q11EdgeS001G000082P02LogValue_exact q11EdgeS001G000082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P02U = N3.frac (2382215259058374998941) (1251206922395609045000) := rfl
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
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (2382215259058374998941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382215259058374998941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P02LogValue.lo = N3.frac (708765848607) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G000082P02LogValue.hi = N3.frac (22148932769) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (708765848607 : Int) * (1099511627776 : Int) = (708765848607 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.lo) = N3.frac (708765848607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (22148932769 : Int) * (34359738368 : Int) = (22148932769 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.hi) = N3.frac (22148932769) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P02AtanValue.lo = N3.frac (210759312699) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G000082P02AtanValue.hi = N3.frac (843037250797) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((708765848607 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390745779169 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.lo) - (1 : Rat)) = N3.frac (-390745779169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382215259058374998941 : Int) * (-390745779169 : Int) * (1375716559927795410502858833920000 : Int) = (-930840557549045924216190594860029 : Int) * 1251206922395609045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.lo) - (1 : Rat))) = N3.frac (-930840557549045924216190594860029) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (210759312699 : Int) * (537389281221795082227679232 : Int) = (58582372666099478067421875 : Int) * 250241384479121809 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.lo) = N3.frac (58582372666099478067421875) (537389281221795082227679232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-930840557549045924216190594860029 : Int) * 537389281221795082227679232 + (58582372666099478067421875 : Int) * 1375716559927795410502858833920000) * (1375716559927795410502858833920000 : Int) = (-780869683523831260363590594860029 : Int) * 1375716559927795410502858833920000 * 537389281221795082227679232 := rfl
  have hBridge57 : ((q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.lo)) = N3.frac (-780869683523831260363590594860029) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((22148932769 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-12210805599 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.hi) - (1 : Rat)) = N3.frac (-12210805599) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42991142497743606578214338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382215259058374998941 : Int) * (-12210805599 : Int) * (42991142497743606578214338560000 : Int) = (-29088767423333240904910381870659 : Int) * 1251206922395609045000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.hi) - (1 : Rat))) = N3.frac (-29088767423333240904910381870659) (42991142497743606578214338560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (843037250797 : Int) * (2149557124887180328910716928 : Int) = (234329490664675870913203125 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.hi) = N3.frac (234329490664675870913203125) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42991142497743606578214338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42991142497743606578214338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29088767423333240904910381870659 : Int) * 2149557124887180328910716928 + (234329490664675870913203125 : Int) * 42991142497743606578214338560000) * (42991142497743606578214338560000 : Int) = (-24402177610039723486646319370659 : Int) * 42991142497743606578214338560000 * 2149557124887180328910716928 := rfl
  have hBridge77 : ((q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.hi)) = N3.frac (-24402177610039723486646319370659) (42991142497743606578214338560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375716559927795410502858833920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-624093161209 : Int) * 1375716559927795410502858833920000 ≤ (-780869683523831260363590594860029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690853756605845434409692740714496 rfl
  have hInt80 : (-780869683523831260363590594860029 : Int) * 1099511627776 < ((-624093161209 : Int)+1) * 1375716559927795410502858833920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684862803321949976093166093205503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.lo))) = N3.frac (-624093161209) 1099511627776 := root129_rdn_cert (-624093161209 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42991142497743606578214338560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-624093161206 : Int)-1) * 42991142497743606578214338560000 < (-24402177610039723486646319370659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23571563147674038692519258095615 rfl
  have hInt84 : (-24402177610039723486646319370659 : Int) * 1099511627776 ≤ (-624093161206 : Int) * 42991142497743606578214338560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19419579350069567885695080464384 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.hi))) = N3.frac (-624093161206) 1099511627776 := root129_rup_cert (-624093161206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P02.g.lo = N3.frac (-624093161209) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-624093161209 : Int) * 1099511627776 = (-624093161209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.lo))) = q11EdgeS001G000082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P02.g.hi = N3.frac (-312046580603) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-624093161206 : Int) * 549755813888 = (-312046580603 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P02AtanValue.hi))) = q11EdgeS001G000082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P02.l.lo = N3.frac (708765848607) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (708765848607 : Int) * 1099511627776 = (708765848607 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.lo) = q11EdgeS001G000082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P02.l.hi = N3.frac (22148932769) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (22148932769 : Int) * 34359738368 = (22148932769 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P02LogValue.hi) = q11EdgeS001G000082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P02.a.lo = N3.frac (210759312699) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (210759312699 : Int) * 137438953472 = (210759312699 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G000082P02AtanValue.lo = q11EdgeS001G000082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P02.a.hi = N3.frac (843037250797) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (843037250797 : Int) * 549755813888 = (843037250797 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G000082P02AtanValue.hi = q11EdgeS001G000082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P02_exact : edge (q11EdgeS001G000082X - pinnedEdge 2) q11EdgeS001G000082Y = q11EdgeS001G000082P02 := by
  rw [q11EdgeS001G000082P02U_exact]
  exact q11EdgeS001G000082P02AtU_exact

end Li2Lean.P0.Q11Data
end
