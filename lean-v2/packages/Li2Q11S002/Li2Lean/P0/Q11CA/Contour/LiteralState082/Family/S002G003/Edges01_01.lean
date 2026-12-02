/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P01U : Rat := ((1268274961345844100487 : Rat) / 627570522951553502500)
def q11EdgeS002G003082P01LogArgument : Rat := ((1616946427208203423771724403855662153637169 : Rat) / 393844761277686341455160678120017506250000)
def q11EdgeS002G003082P01AtanArgument : Rat := ((1268274961345844100487 : Rat) / 91788069112500000000)
theorem q11EdgeS002G003082P01U_exact : q11EdgeS002G003082X - pinnedEdge 1 = q11EdgeS002G003082P01U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (12 : Int) * 1255141045903107005000) * (627570522951553502500 : Int) = (1268274961345844100487 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 1) = N3.frac (1268274961345844100487) (627570522951553502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P01U = N3.frac (1268274961345844100487) (627570522951553502500) := rfl
  have hInt9 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1268274961345844100487 : Int) * 627570522951553502500 = (1268274961345844100487 : Int) * 627570522951553502500 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 1) = q11EdgeS002G003082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P01LogArgument_exact : q11EdgeS002G003082P01U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P01LogArgument := by
  have hBridge1 : q11EdgeS002G003082P01U = N3.frac (1268274961345844100487) (627570522951553502500) := rfl
  have hInt2 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268274961345844100487 : Int) * (1268274961345844100487 : Int) * (393844761277686341455160678120017506250000 : Int) = (1608521377576802347234068153855662153637169 : Int) * 627570522951553502500 * 627570522951553502500 := rfl
  have hBridge6 : (q11EdgeS002G003082P01U * q11EdgeS002G003082P01U) = N3.frac (1608521377576802347234068153855662153637169) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01U ^ 2) = (q11EdgeS002G003082P01U * q11EdgeS002G003082P01U) := pow_two q11EdgeS002G003082P01U
  have hBridge8 : (q11EdgeS002G003082P01U ^ 2) = N3.frac (1608521377576802347234068153855662153637169) (393844761277686341455160678120017506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1608521377576802347234068153855662153637169 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 393844761277686341455160678120017506250000) * (393844761277686341455160678120017506250000 : Int) = (1616946427208203423771724403855662153637169 : Int) * 393844761277686341455160678120017506250000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P01U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (1616946427208203423771724403855662153637169) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P01LogArgument = N3.frac (1616946427208203423771724403855662153637169) (393844761277686341455160678120017506250000) := rfl
  have hInt23 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1616946427208203423771724403855662153637169 : Int) * 393844761277686341455160678120017506250000 = (1616946427208203423771724403855662153637169 : Int) * 393844761277686341455160678120017506250000 := rfl
  have hBridge26 : ((q11EdgeS002G003082P01U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P01AtanArgument_exact : q11EdgeS002G003082P01U / q11EdgeS002G003082Y = q11EdgeS002G003082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P01U = N3.frac (1268274961345844100487) (627570522951553502500) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1268274961345844100487 : Int) * 251028209180621401 * (91788069112500000000 : Int) = (1268274961345844100487 : Int) * 627570522951553502500 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P01U / q11EdgeS002G003082Y) = N3.frac (1268274961345844100487) (91788069112500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P01AtanArgument = N3.frac (1268274961345844100487) (91788069112500000000) := rfl
  have hInt10 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268274961345844100487 : Int) * 91788069112500000000 = (1268274961345844100487 : Int) * 91788069112500000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P01U / q11EdgeS002G003082Y) = q11EdgeS002G003082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P01LogK : Int := 2
def q11EdgeS002G003082P01LogDown : Rat := ((1128522944191 : Rat) / 1099511627776)
def q11EdgeS002G003082P01LogUp : Rat := ((17633171003 : Rat) / 17179869184)
def q11EdgeS002G003082P01LogY : Rat := ((29011316415 : Rat) / 2228034571967)
theorem q11EdgeS002G003082P01LogK_exact : logRed q11EdgeS002G003082P01LogArgument = q11EdgeS002G003082P01LogK := by
  have hBridge1 : q11EdgeS002G003082P01LogArgument = N3.frac (1616946427208203423771724403855662153637169) (393844761277686341455160678120017506250000) := rfl
  have hInt2 : (393844761277686341455160678120017506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-119376480403493649422591035263090188469071 : Int) * 1616946427208203423771724403855662153637169 + (490105220277447441130122638686878945573042 : Int) * 393844761277686341455160678120017506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P01LogArgument.num = (1616946427208203423771724403855662153637169 : Int) ∧ q11EdgeS002G003082P01LogArgument.den = (393844761277686341455160678120017506250000 : Nat) := N3.canonical hInt2 (-119376480403493649422591035263090188469071) (490105220277447441130122638686878945573042) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1616946427208203423771724403855662153637169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1616946427208203423771724403855662153637169 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1616946427208203423771724403855662153637169 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393844761277686341455160678120017506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393844761277686341455160678120017506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393844761277686341455160678120017506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1616946427208203423771724403855662153637169 : Int) * 1 * (1575379045110745365820642712480070025000000 : Int) = (1616946427208203423771724403855662153637169 : Int) * 393844761277686341455160678120017506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P01LogArgument / pow2z (2 : Int)) = N3.frac (1616946427208203423771724403855662153637169) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1616946427208203423771724403855662153637169 : Int) * 3 ≤ (4 : Int) * 1575379045110745365820642712480070025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1450676898818371191967397638353293639088493 rfl
  have hBridge42 : (q11EdgeS002G003082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt45 : (2 : Int) * 1575379045110745365820642712480070025000000 ≤ (1616946427208203423771724403855662153637169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1700081191403119539673887786606846410911507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1616946427208203423771724403855662153637169 : Int) - (Nat.log2 393844761277686341455160678120017506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G003082P01LogDown_exact : rdn (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK) = q11EdgeS002G003082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogArgument = N3.frac (1616946427208203423771724403855662153637169) (393844761277686341455160678120017506250000) := rfl
  have hInt10 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1616946427208203423771724403855662153637169 : Int) * 1 * (1575379045110745365820642712480070025000000 : Int) = (1616946427208203423771724403855662153637169 : Int) * 393844761277686341455160678120017506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK) = N3.frac (1616946427208203423771724403855662153637169) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1575379045110745365820642712480070025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128522944191 : Int) * 1575379045110745365820642712480070025000000 ≤ (1616946427208203423771724403855662153637169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1094677845363977993905381077074511311406144 rfl
  have hInt18 : (1616946427208203423771724403855662153637169 : Int) * 1099511627776 < ((1128522944191 : Int)+1) * 1575379045110745365820642712480070025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480701199746767371915261635405558713593855 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK)) = N3.frac (1128522944191) 1099511627776 := root129_rdn_cert (1128522944191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P01LogDown = N3.frac (1128522944191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128522944191 : Int) * 1099511627776 = (1128522944191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK)) = q11EdgeS002G003082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P01LogUp_exact : rup (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK) = q11EdgeS002G003082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogArgument = N3.frac (1616946427208203423771724403855662153637169) (393844761277686341455160678120017506250000) := rfl
  have hInt10 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1616946427208203423771724403855662153637169 : Int) * 1 * (1575379045110745365820642712480070025000000 : Int) = (1616946427208203423771724403855662153637169 : Int) * 393844761277686341455160678120017506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK) = N3.frac (1616946427208203423771724403855662153637169) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1575379045110745365820642712480070025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128522944192 : Int)-1) * 1575379045110745365820642712480070025000000 < (1616946427208203423771724403855662153637169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1094677845363977993905381077074511311406143 rfl
  have hInt18 : (1616946427208203423771724403855662153637169 : Int) * 1099511627776 ≤ (1128522944192 : Int) * 1575379045110745365820642712480070025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480701199746767371915261635405558713593856 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK)) = N3.frac (1128522944192) 1099511627776 := root129_rup_cert (1128522944192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P01LogUp = N3.frac (17633171003) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128522944192 : Int) * 17179869184 = (17633171003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P01LogArgument / pow2z q11EdgeS002G003082P01LogK)) = q11EdgeS002G003082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P01LogY_exact : logCoordinate q11EdgeS002G003082P01LogDown = q11EdgeS002G003082P01LogY := by
  have hBridge1 : q11EdgeS002G003082P01LogDown = N3.frac (1128522944191) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1128522944191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (29011316415 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P01LogDown - (1 : Rat)) = N3.frac (29011316415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1128522944191 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2228034571967 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P01LogDown + (1 : Rat)) = N3.frac (2228034571967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29011316415 : Int) * 1099511627776 * (2228034571967 : Int) = (29011316415 : Int) * 1099511627776 * (2228034571967 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P01LogDown - (1 : Rat)) / (q11EdgeS002G003082P01LogDown + (1 : Rat))) = N3.frac (29011316415) (2228034571967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P01LogDown = ((q11EdgeS002G003082P01LogDown - (1 : Rat)) / (q11EdgeS002G003082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P01LogDown = N3.frac (29011316415) (2228034571967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt23 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29011316415 : Int) * 2228034571967 = (29011316415 : Int) * 2228034571967 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P01LogDown = q11EdgeS002G003082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P01LogH0 : Rat := ((232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348 : Rat) / 232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573)
def q11EdgeS002G003082P01LogH1 : Rat := ((46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037 : Rat) / 140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671)
def q11EdgeS002G003082P01LogH2 : Rat := ((9420520018022573253689139022106073423061327561125033746372873880268830651488 : Rat) / 47096895656350250205173795816960506248429767686239843235458119952393116408065)
def q11EdgeS002G003082P01LogH3 : Rat := ((271105083714273082348447369638526385108893511563831 : Rat) / 1897485329584554741132871640395218415262664302403917)
def q11EdgeS002G003082P01LogH4 : Rat := ((54613093501003083160810004 : Rat) / 491449667334137117322659811)
def q11EdgeS002G003082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P01LogP1 : Rat := ((841656480131248452225 : Rat) / 4964138053880172902249089)
def q11EdgeS002G003082P01LogP2 : Rat := ((708385630546922620627509492211458107450625 : Rat) / 24642666617981230404323008316821018380034601329921)
def q11EdgeS002G003082P01LogP3 : Rat := ((596217356381677885297439304575484725493604380313322271858890625 : Rat) / 122329599107403247286165703420676639606311084899324268144047064811410691969)
def q11EdgeS002G003082P01LogP4 : Rat := ((501810201565361150648062966896450360834126056147256694490960748871600068136812890625 : Rat) / 607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241)
def q11EdgeS002G003082P01LogP5 : Rat := ((422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625 : Rat) / 3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449)
def q11EdgeS002G003082P01LogP6 : Rat := ((355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625 : Rat) / 14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961)
theorem q11EdgeS002G003082P01LogH6_exact : hsum (q11EdgeS002G003082P01LogY ^ 2) 6 0 = q11EdgeS002G003082P01LogH6 := by
  have hBridge1 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt2 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge6 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge8 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P01LogH5_exact : hsum (q11EdgeS002G003082P01LogY ^ 2) 5 1 = q11EdgeS002G003082P01LogH5 := by
  have hBridge1 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt2 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge6 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge8 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841656480131248452225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4964138053880172902249089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH6)) = q11EdgeS002G003082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 5 0 q11EdgeS002G003082P01LogH6 q11EdgeS002G003082P01LogH5 q11EdgeS002G003082P01LogH6_exact hBridge32
theorem q11EdgeS002G003082P01LogH4_exact : hsum (q11EdgeS002G003082P01LogY ^ 2) 4 2 = q11EdgeS002G003082P01LogH4 := by
  have hBridge1 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt2 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge6 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge8 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogH4 = N3.frac (54613093501003083160810004) (491449667334137117322659811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54605518592681901924739979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841656480131248452225 : Int) * (1 : Int) * (54605518592681901924739979 : Int) = (841656480131248452225 : Int) * 4964138053880172902249089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH5) = N3.frac (841656480131248452225) (54605518592681901924739979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54605518592681901924739979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491449667334137117322659811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54605518592681901924739979 + (841656480131248452225 : Int) * 9) * (491449667334137117322659811 : Int) = (54613093501003083160810004 : Int) * 9 * 54605518592681901924739979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH5)) = N3.frac (54613093501003083160810004) (491449667334137117322659811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491449667334137117322659811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491449667334137117322659811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54613093501003083160810004 : Int) * 491449667334137117322659811 = (54613093501003083160810004 : Int) * 491449667334137117322659811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH5)) = q11EdgeS002G003082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 4 1 q11EdgeS002G003082P01LogH5 q11EdgeS002G003082P01LogH4 q11EdgeS002G003082P01LogH5_exact hBridge32
theorem q11EdgeS002G003082P01LogH3_exact : hsum (q11EdgeS002G003082P01LogY ^ 2) 3 3 = q11EdgeS002G003082P01LogH3 := by
  have hBridge1 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt2 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge6 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge8 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogH3 = N3.frac (271105083714273082348447369638526385108893511563831) (1897485329584554741132871640395218415262664302403917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P01LogH4 = N3.frac (54613093501003083160810004) (491449667334137117322659811) := rfl
  have hInt19 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491449667334137117322659811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271069332797793534447553091485031202180380614629131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841656480131248452225 : Int) * (54613093501003083160810004 : Int) * (271069332797793534447553091485031202180380614629131 : Int) = (5107273782792557270611164785026132644699562100 : Int) * 4964138053880172902249089 * 491449667334137117322659811 := rfl
  have hBridge23 : ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH4) = N3.frac (5107273782792557270611164785026132644699562100) (271069332797793534447553091485031202180380614629131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271069332797793534447553091485031202180380614629131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1897485329584554741132871640395218415262664302403917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271069332797793534447553091485031202180380614629131 + (5107273782792557270611164785026132644699562100 : Int) * 7) * (1897485329584554741132871640395218415262664302403917 : Int) = (271105083714273082348447369638526385108893511563831 : Int) * 7 * 271069332797793534447553091485031202180380614629131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH4)) = N3.frac (271105083714273082348447369638526385108893511563831) (1897485329584554741132871640395218415262664302403917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1897485329584554741132871640395218415262664302403917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1897485329584554741132871640395218415262664302403917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271105083714273082348447369638526385108893511563831 : Int) * 1897485329584554741132871640395218415262664302403917 = (271105083714273082348447369638526385108893511563831 : Int) * 1897485329584554741132871640395218415262664302403917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH4)) = q11EdgeS002G003082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 3 2 q11EdgeS002G003082P01LogH4 q11EdgeS002G003082P01LogH3 q11EdgeS002G003082P01LogH4_exact hBridge32
theorem q11EdgeS002G003082P01LogH2_exact : hsum (q11EdgeS002G003082P01LogY ^ 2) 2 4 = q11EdgeS002G003082P01LogH2 := by
  have hBridge1 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt2 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge6 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge8 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogH2 = N3.frac (9420520018022573253689139022106073423061327561125033746372873880268830651488) (47096895656350250205173795816960506248429767686239843235458119952393116408065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P01LogH3 = N3.frac (271105083714273082348447369638526385108893511563831) (1897485329584554741132871640395218415262664302403917) := rfl
  have hInt19 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1897485329584554741132871640395218415262664302403917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9419379131270050041034759163392101249685953537247968647091623990478623281613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841656480131248452225 : Int) * (271105083714273082348447369638526385108893511563831 : Int) * (9419379131270050041034759163392101249685953537247968647091623990478623281613 : Int) = (228177350504642530875971742794434675074804775413019856249977958041473975 : Int) * 4964138053880172902249089 * 1897485329584554741132871640395218415262664302403917 := rfl
  have hBridge23 : ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH3) = N3.frac (228177350504642530875971742794434675074804775413019856249977958041473975) (9419379131270050041034759163392101249685953537247968647091623990478623281613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9419379131270050041034759163392101249685953537247968647091623990478623281613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47096895656350250205173795816960506248429767686239843235458119952393116408065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9419379131270050041034759163392101249685953537247968647091623990478623281613 + (228177350504642530875971742794434675074804775413019856249977958041473975 : Int) * 5) * (47096895656350250205173795816960506248429767686239843235458119952393116408065 : Int) = (9420520018022573253689139022106073423061327561125033746372873880268830651488 : Int) * 5 * 9419379131270050041034759163392101249685953537247968647091623990478623281613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH3)) = N3.frac (9420520018022573253689139022106073423061327561125033746372873880268830651488) (47096895656350250205173795816960506248429767686239843235458119952393116408065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47096895656350250205173795816960506248429767686239843235458119952393116408065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47096895656350250205173795816960506248429767686239843235458119952393116408065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9420520018022573253689139022106073423061327561125033746372873880268830651488 : Int) * 47096895656350250205173795816960506248429767686239843235458119952393116408065 = (9420520018022573253689139022106073423061327561125033746372873880268830651488 : Int) * 47096895656350250205173795816960506248429767686239843235458119952393116408065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH3)) = q11EdgeS002G003082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 2 3 q11EdgeS002G003082P01LogH3 q11EdgeS002G003082P01LogH2 q11EdgeS002G003082P01LogH3_exact hBridge32
theorem q11EdgeS002G003082P01LogH1_exact : hsum (q11EdgeS002G003082P01LogY ^ 2) 1 5 = q11EdgeS002G003082P01LogH1 := by
  have hBridge1 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt2 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge6 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge8 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogH1 = N3.frac (46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037) (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P01LogH2 = N3.frac (9420520018022573253689139022106073423061327561125033746372873880268830651488) (47096895656350250205173795816960506248429767686239843235458119952393116408065) := rfl
  have hInt19 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47096895656350250205173795816960506248429767686239843235458119952393116408065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46759098389462419895269322077416882923580121299906681479678192567057851325234624270395407245519700557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841656480131248452225 : Int) * (9420520018022573253689139022106073423061327561125033746372873880268830651488 : Int) * (46759098389462419895269322077416882923580121299906681479678192567057851325234624270395407245519700557 : Int) = (1585768343874968847352447921646964342363923995154497521300960111292667672871582166431687678632160 : Int) * 4964138053880172902249089 * 47096895656350250205173795816960506248429767686239843235458119952393116408065 := rfl
  have hBridge23 : ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH2) = N3.frac (1585768343874968847352447921646964342363923995154497521300960111292667672871582166431687678632160) (46759098389462419895269322077416882923580121299906681479678192567057851325234624270395407245519700557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46759098389462419895269322077416882923580121299906681479678192567057851325234624270395407245519700557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46759098389462419895269322077416882923580121299906681479678192567057851325234624270395407245519700557 + (1585768343874968847352447921646964342363923995154497521300960111292667672871582166431687678632160 : Int) * 3) * (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 : Int) = (46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037 : Int) * 3 * 46759098389462419895269322077416882923580121299906681479678192567057851325234624270395407245519700557 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH2)) = N3.frac (46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037) (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037 : Int) * 140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 = (46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037 : Int) * 140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH2)) = q11EdgeS002G003082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 1 4 q11EdgeS002G003082P01LogH2 q11EdgeS002G003082P01LogH1 q11EdgeS002G003082P01LogH2_exact hBridge32
theorem q11EdgeS002G003082P01LogH0_exact : hsum (q11EdgeS002G003082P01LogY ^ 2) 0 6 = q11EdgeS002G003082P01LogH0 := by
  have hBridge1 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt2 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge6 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge8 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P01LogH0 = N3.frac (232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348) (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P01LogH1 = N3.frac (46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037) (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671) := rfl
  have hInt19 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (841656480131248452225 : Int) * (46763855694494044801811379421181823816607213071892144972242095447391729328253239016894702308555597037 : Int) * (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) = (13119700727064498936276819687431293899629374417643689547814537147272612900997089695719210753159062663419968748822348685775 : Int) * 4964138053880172902249089 * 140277295168387259685807966232250648770740363899720044439034577701173553975703872811186221736559101671 := rfl
  have hBridge23 : ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH1) = N3.frac (13119700727064498936276819687431293899629374417643689547814537147272612900997089695719210753159062663419968748822348685775) (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 + (13119700727064498936276819687431293899629374417643689547814537147272612900997089695719210753159062663419968748822348685775 : Int) * 1) * (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) = (232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348 : Int) * 1 * 232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH1)) = N3.frac (232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348) (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348 : Int) * 232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 = (232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348 : Int) * 232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P01LogY ^ 2) * q11EdgeS002G003082P01LogH1)) = q11EdgeS002G003082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 0 5 q11EdgeS002G003082P01LogH1 q11EdgeS002G003082P01LogH0 q11EdgeS002G003082P01LogH1_exact hBridge32
theorem q11EdgeS002G003082P01LogP0_exact : (q11EdgeS002G003082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P01LogP0 := by
  have hBridge1 : q11EdgeS002G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P01LogP1_exact : (q11EdgeS002G003082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P01LogP1 := by
  have hBridge1 : q11EdgeS002G003082P01LogP1 = N3.frac (841656480131248452225) (4964138053880172902249089) := rfl
  have hBridge2 : q11EdgeS002G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt4 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge8 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge10 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (841656480131248452225 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 1 * 4964138053880172902249089 := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogP0 * (q11EdgeS002G003082P01LogY ^ 2)) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (841656480131248452225 : Int) * 4964138053880172902249089 = (841656480131248452225 : Int) * 4964138053880172902249089 := rfl
  have hBridge19 : (q11EdgeS002G003082P01LogP0 * (q11EdgeS002G003082P01LogY ^ 2)) = q11EdgeS002G003082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 0 q11EdgeS002G003082P01LogP0 q11EdgeS002G003082P01LogP1 q11EdgeS002G003082P01LogP0_exact hBridge19
theorem q11EdgeS002G003082P01LogP2_exact : (q11EdgeS002G003082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P01LogP2 := by
  have hBridge1 : q11EdgeS002G003082P01LogP2 = N3.frac (708385630546922620627509492211458107450625) (24642666617981230404323008316821018380034601329921) := rfl
  have hBridge2 : q11EdgeS002G003082P01LogP1 = N3.frac (841656480131248452225) (4964138053880172902249089) := rfl
  have hBridge3 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt4 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge8 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge10 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge9.trans hBridge8
  have hInt11 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24642666617981230404323008316821018380034601329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (841656480131248452225 : Int) * (841656480131248452225 : Int) * (24642666617981230404323008316821018380034601329921 : Int) = (708385630546922620627509492211458107450625 : Int) * 4964138053880172902249089 * 4964138053880172902249089 := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogP1 * (q11EdgeS002G003082P01LogY ^ 2)) = N3.frac (708385630546922620627509492211458107450625) (24642666617981230404323008316821018380034601329921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24642666617981230404323008316821018380034601329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24642666617981230404323008316821018380034601329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (708385630546922620627509492211458107450625 : Int) * 24642666617981230404323008316821018380034601329921 = (708385630546922620627509492211458107450625 : Int) * 24642666617981230404323008316821018380034601329921 := rfl
  have hBridge19 : (q11EdgeS002G003082P01LogP1 * (q11EdgeS002G003082P01LogY ^ 2)) = q11EdgeS002G003082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 1 q11EdgeS002G003082P01LogP1 q11EdgeS002G003082P01LogP2 q11EdgeS002G003082P01LogP1_exact hBridge19
theorem q11EdgeS002G003082P01LogP3_exact : (q11EdgeS002G003082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P01LogP3 := by
  have hBridge1 : q11EdgeS002G003082P01LogP3 = N3.frac (596217356381677885297439304575484725493604380313322271858890625) (122329599107403247286165703420676639606311084899324268144047064811410691969) := rfl
  have hBridge2 : q11EdgeS002G003082P01LogP2 = N3.frac (708385630546922620627509492211458107450625) (24642666617981230404323008316821018380034601329921) := rfl
  have hBridge3 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt4 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge8 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge10 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge9.trans hBridge8
  have hInt11 : (24642666617981230404323008316821018380034601329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122329599107403247286165703420676639606311084899324268144047064811410691969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (708385630546922620627509492211458107450625 : Int) * (841656480131248452225 : Int) * (122329599107403247286165703420676639606311084899324268144047064811410691969 : Int) = (596217356381677885297439304575484725493604380313322271858890625 : Int) * 24642666617981230404323008316821018380034601329921 * 4964138053880172902249089 := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogP2 * (q11EdgeS002G003082P01LogY ^ 2)) = N3.frac (596217356381677885297439304575484725493604380313322271858890625) (122329599107403247286165703420676639606311084899324268144047064811410691969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122329599107403247286165703420676639606311084899324268144047064811410691969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122329599107403247286165703420676639606311084899324268144047064811410691969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (596217356381677885297439304575484725493604380313322271858890625 : Int) * 122329599107403247286165703420676639606311084899324268144047064811410691969 = (596217356381677885297439304575484725493604380313322271858890625 : Int) * 122329599107403247286165703420676639606311084899324268144047064811410691969 := rfl
  have hBridge19 : (q11EdgeS002G003082P01LogP2 * (q11EdgeS002G003082P01LogY ^ 2)) = q11EdgeS002G003082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 2 q11EdgeS002G003082P01LogP2 q11EdgeS002G003082P01LogP3 q11EdgeS002G003082P01LogP2_exact hBridge19
theorem q11EdgeS002G003082P01LogP4_exact : (q11EdgeS002G003082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P01LogP4 := by
  have hBridge1 : q11EdgeS002G003082P01LogP4 = N3.frac (501810201565361150648062966896450360834126056147256694490960748871600068136812890625) (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241) := rfl
  have hBridge2 : q11EdgeS002G003082P01LogP3 = N3.frac (596217356381677885297439304575484725493604380313322271858890625) (122329599107403247286165703420676639606311084899324268144047064811410691969) := rfl
  have hBridge3 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt4 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge8 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge10 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge9.trans hBridge8
  have hInt11 : (122329599107403247286165703420676639606311084899324268144047064811410691969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (596217356381677885297439304575484725493604380313322271858890625 : Int) * (841656480131248452225 : Int) * (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 : Int) = (501810201565361150648062966896450360834126056147256694490960748871600068136812890625 : Int) * 122329599107403247286165703420676639606311084899324268144047064811410691969 * 4964138053880172902249089 := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogP3 * (q11EdgeS002G003082P01LogY ^ 2)) = N3.frac (501810201565361150648062966896450360834126056147256694490960748871600068136812890625) (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501810201565361150648062966896450360834126056147256694490960748871600068136812890625 : Int) * 607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 = (501810201565361150648062966896450360834126056147256694490960748871600068136812890625 : Int) * 607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 := rfl
  have hBridge19 : (q11EdgeS002G003082P01LogP3 * (q11EdgeS002G003082P01LogY ^ 2)) = q11EdgeS002G003082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 3 q11EdgeS002G003082P01LogP3 q11EdgeS002G003082P01LogP4 q11EdgeS002G003082P01LogP3_exact hBridge19
theorem q11EdgeS002G003082P01LogP5_exact : (q11EdgeS002G003082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P01LogP5 := by
  have hBridge1 : q11EdgeS002G003082P01LogP5 = N3.frac (422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625) (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449) := rfl
  have hBridge2 : q11EdgeS002G003082P01LogP4 = N3.frac (501810201565361150648062966896450360834126056147256694490960748871600068136812890625) (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241) := rfl
  have hBridge3 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt4 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge8 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge10 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge9.trans hBridge8
  have hInt11 : (607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501810201565361150648062966896450360834126056147256694490960748871600068136812890625 : Int) * (841656480131248452225 : Int) * (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 : Int) = (422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625 : Int) * 607261018044966492146354832174245232773767809089697162073742760611140926301748367147992301889866241 * 4964138053880172902249089 := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogP4 * (q11EdgeS002G003082P01LogY ^ 2)) = N3.frac (422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625) (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625 : Int) * 3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 = (422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625 : Int) * 3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 := rfl
  have hBridge19 : (q11EdgeS002G003082P01LogP4 * (q11EdgeS002G003082P01LogY ^ 2)) = q11EdgeS002G003082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 4 q11EdgeS002G003082P01LogP4 q11EdgeS002G003082P01LogP5 q11EdgeS002G003082P01LogP4_exact hBridge19
theorem q11EdgeS002G003082P01LogP6_exact : (q11EdgeS002G003082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P01LogP6 := by
  have hBridge1 : q11EdgeS002G003082P01LogP6 = N3.frac (355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625) (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961) := rfl
  have hBridge2 : q11EdgeS002G003082P01LogP5 = N3.frac (422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625) (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449) := rfl
  have hBridge3 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hInt4 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge8 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge10 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge9.trans hBridge8
  have hInt11 : (3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (422351807943454168249367318732126255293880921999204235971568303545143167858414520144223731438959462890625 : Int) * (841656480131248452225 : Int) * (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 : Int) = (355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625 : Int) * 3014527528315032521449020231245619486484875296270208265283420609324988288012563342921810138540534868880758681218246274104449 * 4964138053880172902249089 := rfl
  have hBridge15 : (q11EdgeS002G003082P01LogP5 * (q11EdgeS002G003082P01LogY ^ 2)) = N3.frac (355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625) (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625 : Int) * 14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 = (355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625 : Int) * 14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 := rfl
  have hBridge19 : (q11EdgeS002G003082P01LogP5 * (q11EdgeS002G003082P01LogY ^ 2)) = q11EdgeS002G003082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01LogY ^ 2) 5 q11EdgeS002G003082P01LogP5 q11EdgeS002G003082P01LogP6 q11EdgeS002G003082P01LogP5_exact hBridge19
def q11EdgeS002G003082P01LogPositive : QI := ⟨((1552881947029 : Rat) / 1099511627776), ((1552881947031 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P01LogPositive_exact : logPos q11EdgeS002G003082P01LogArgument q11EdgeS002G003082P01LogK = q11EdgeS002G003082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P01LogArgument q11EdgeS002G003082P01LogK q11EdgeS002G003082P01LogDown q11EdgeS002G003082P01LogUp q11EdgeS002G003082P01LogY q11EdgeS002G003082P01LogH0 q11EdgeS002G003082P01LogP6 q11EdgeS002G003082P01LogPositive
    q11EdgeS002G003082P01LogDown_exact q11EdgeS002G003082P01LogUp_exact q11EdgeS002G003082P01LogY_exact q11EdgeS002G003082P01LogH0_exact q11EdgeS002G003082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P01LogDown = N3.frac (1128522944191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P01LogUp = N3.frac (17633171003) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G003082P01LogY = N3.frac (29011316415) (2228034571967) := rfl
  have hBridge7 : q11EdgeS002G003082P01LogH0 = N3.frac (232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348) (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573) := rfl
  have hBridge8 : q11EdgeS002G003082P01LogP6 = N3.frac (355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625) (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1128522944191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128522944190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2228034571967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228034571966 rfl
  have hInt15 : (0 : Int) * 2228034571967 ≤ (29011316415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29011316415 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G003082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29011316415 : Int) * (232131739380984568650510834625600131753235027187223680116371201455171370789868374494675099878374343966481838422553785454728348 : Int) * (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 : Int) = (6734447341146059555352259374709023481558790073589673629236788947009685076034159888666735055193246108629650768827612342183148761698232420 : Int) * 2228034571967 * 232118619680257504151574557805912700459335397812806036426823386918024098176967377404979380667621184903818418453804963106042573 := rfl
  have hBridge21 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0) = N3.frac (6734447341146059555352259374709023481558790073589673629236788947009685076034159888666735055193246108629650768827612342183148761698232420) (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6734447341146059555352259374709023481558790073589673629236788947009685076034159888666735055193246108629650768827612342183148761698232420 : Int) * (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 : Int) = (13468894682292119110704518749418046963117580147179347258473577894019370152068319777333470110386492217259301537655224684366297523396464840 : Int) * 1 * 517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) = N3.frac (13468894682292119110704518749418046963117580147179347258473577894019370152068319777333470110386492217259301537655224684366297523396464840) (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33341492015274971899105962192300653702085442343685331844921188894812757715621316020423359906040740498573076405723037095725735692427948885455606557958655899492287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29011316415 : Int) * (355475136050756695377099079614073645365319002739611883574771067094308728701931324602926711846775404924691564068911855712890625 : Int) * (33341492015274971899105962192300653702085442343685331844921188894812757715621316020423359906040740498573076405723037095725735692427948885455606557958655899492287 : Int) = (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375 : Int) * 2228034571967 * 14964530817777993355164435021621863800145271645762472400823837164426165081089854591403227610041343204841635074719482877571559795072969073611401096961 := rfl
  have hBridge31 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) = N3.frac (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375) (33341492015274971899105962192300653702085442343685331844921188894812757715621316020423359906040740498573076405723037095725735692427948885455606557958655899492287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2228034571967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29011316415 : Int) * (29011316415 : Int) * (4964138053880172902249089 : Int) = (841656480131248452225 : Int) * 2228034571967 * 2228034571967 := rfl
  have hBridge36 : (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) = N3.frac (841656480131248452225) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G003082P01LogY ^ 2) = (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogY) := pow_two q11EdgeS002G003082P01LogY
  have hBridge38 : (q11EdgeS002G003082P01LogY ^ 2) = N3.frac (841656480131248452225) (4964138053880172902249089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4964138053880172902249089 - (841656480131248452225 : Int) * 1) * (4964138053880172902249089 : Int) = (4963296397400041653796864 : Int) * 1 * 4964138053880172902249089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2)) = N3.frac (4963296397400041653796864) (4964138053880172902249089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33341492015274971899105962192300653702085442343685331844921188894812757715621316020423359906040740498573076405723037095725735692427948885455606557958655899492287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4964138053880172902249089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33335839053470260205181477949942799199017240695754953263949898860430582928209903655426685037619054058220632047768092810198524620165753189926659686635405010010112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4963296397400041653796864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375 : Int) * 4964138053880172902249089 * (33335839053470260205181477949942799199017240695754953263949898860430582928209903655426685037619054058220632047768092810198524620165753189926659686635405010010112 : Int) = (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375 : Int) * 33341492015274971899105962192300653702085442343685331844921188894812757715621316020423359906040740498573076405723037095725735692427948885455606557958655899492287 * (4963296397400041653796864 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))) = N3.frac (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375) (33335839053470260205181477949942799199017240695754953263949898860430582928209903655426685037619054058220632047768092810198524620165753189926659686635405010010112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33335839053470260205181477949942799199017240695754953263949898860430582928209903655426685037619054058220632047768092810198524620165753189926659686635405010010112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375 : Int) * (16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 : Int) = (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375 : Int) * 1 * 33335839053470260205181477949942799199017240695754953263949898860430582928209903655426685037619054058220632047768092810198524620165753189926659686635405010010112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2)))) = N3.frac (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375) (16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G003082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G003082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G003082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G003082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((17633171003 : Int) * 1099511627776 - (1128522944191 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G003082P01LogUp - q11EdgeS002G003082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128522944191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1128522944191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1128522944191 : Int) = (1 : Int) * 1099511627776 * (1128522944191 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G003082P01LogUp - q11EdgeS002G003082P01LogDown) / q11EdgeS002G003082P01LogDown) = N3.frac (1) (1128522944191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13468894682292119110704518749418046963117580147179347258473577894019370152068319777333470110386492217259301537655224684366297523396464840 : Int) * 16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 - (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375 : Int) * 517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091) * (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) = (33425058226790526693586460159590323815417493789109667999895350771989046110466976736132712093693252747426164359301324118121162638544759209873953354177546056709005 : Int) * 517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 * 16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) = N3.frac (33425058226790526693586460159590323815417493789109667999895350771989046110466976736132712093693252747426164359301324118121162638544759209873953354177546056709005) (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G003082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((33425058226790526693586460159590323815417493789109667999895350771989046110466976736132712093693252747426164359301324118121162638544759209873953354177546056709005 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312) * (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 : Int) = (864332465073248667436880792089425016917705288540092127362362055409560401740514345008006938013089382491742792879087399098087345322448502922624599149118289516542023523171701074929 : Int) * 1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) + ((q11EdgeS002G003082P01LogK : Rat) * L2.lo)) = N3.frac (864332465073248667436880792089425016917705288540092127362362055409560401740514345008006938013089382491742792879087399098087345322448502922624599149118289516542023523171701074929) (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13468894682292119110704518749418046963117580147179347258473577894019370152068319777333470110386492217259301537655224684366297523396464840 : Int) * 16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 + (10312801649633675989764789143489166612805767855891132208681824738660185174068121879655581072442330269709976211484446710831495316162109375 : Int) * 517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091) * (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) = (33425058226790526693588048331044367401519917566637765331553722860238853344827113737142465762210059238195631318786480236982697974881327814667421404456235021552755 : Int) * 517168309444873390662693145390184002229684427355146965361431254989405048899110695734625781620244121403280432023614234936471790965334351091 * 16667919526735130102590738974971399599508620347877476631974949430215291464104951827713342518809527029110316023884046405099262310082876594963329843317702505005056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) = N3.frac (33425058226790526693588048331044367401519917566637765331553722860238853344827113737142465762210059238195631318786480236982697974881327814667421404456235021552755) (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128522944191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33425058226790526693588048331044367401519917566637765331553722860238853344827113737142465762210059238195631318786480236982697974881327814667421404456235021552755 : Int) * 1128522944191 + (1 : Int) * 1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312) * (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) = (33425058227927791833091837964455899600807834852525194807849834984911361279512160271040173917942039744746613151983711895303683185132697788336622969968543204559987 : Int) * 1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 * 1128522944191 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) + ((q11EdgeS002G003082P01LogUp - q11EdgeS002G003082P01LogDown) / q11EdgeS002G003082P01LogDown)) = N3.frac (33425058227927791833091837964455899600807834852525194807849834984911361279512160271040173917942039744746613151983711895303683185132697788336622969968543204559987) (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G003082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((33425058227927791833091837964455899600807834852525194807849834984911361279512160271040173917942039744746613151983711895303683185132697788336622969968543204559987 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312) * (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 : Int) = (864332465073790957715349990989639586877912900990482524599319038854964190579076988892265502346872031331115572506209827486523428741421510947244634326131572360835300689476731032591 : Int) * 1283429803558605017899486901072797769162163766786565700662071106126577442736081290733927373948333581241494333839071573192643197876381497812176397935463092885389312 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) + ((q11EdgeS002G003082P01LogUp - q11EdgeS002G003082P01LogDown) / q11EdgeS002G003082P01LogDown)) + ((q11EdgeS002G003082P01LogK : Rat) * L2.hi)) = N3.frac (864332465073790957715349990989639586877912900990482524599319038854964190579076988892265502346872031331115572506209827486523428741421510947244634326131572360835300689476731032591) (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552881947029 : Int) * 611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 ≤ (864332465073248667436880792089425016917705288540092127362362055409560401740514345008006938013089382491742792879087399098087345322448502922624599149118289516542023523171701074929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217523540676777682827108602031933292976246857417191829525326724982599061510314509230496621070930901904106786293699327774063736929391010007445160729268566447399503234073733627904 rfl
  have hInt114 : (864332465073248667436880792089425016917705288540092127362362055409560401740514345008006938013089382491742792879087399098087345322448502922624599149118289516542023523171701074929 : Int) * 1099511627776 < ((1552881947029 : Int)+1) * 611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394463479605302499200463505794680023160191401128953466887175137603697707982827280555807554281324719644304742216905327106766645358770028301736242400053053008600496765926266372095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) + ((q11EdgeS002G003082P01LogK : Rat) * L2.lo))) = N3.frac (1552881947029) 1099511627776 := root129_rdn_cert (1552881947029 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552881947031 : Int)-1) * 611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 < (864332465073790957715349990989639586877912900990482524599319038854964190579076988892265502346872031331115572506209827486523428741421510947244634326131572360835300689476731032591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201790987201466709053167306825023489075118311556872186059429553882095349344518132950369658482437367038806813990445167822368809998315133078518675702343276448975651319463716847615 rfl
  have hInt118 : (864332465073790957715349990989639586877912900990482524599319038854964190579076988892265502346872031331115572506209827486523428741421510947244634326131572360835300689476731032591 : Int) * 1099511627776 ≤ (1552881947031 : Int) * 611987020282080182027572107826613316136438258546145296412501862586296769493141789786304175352255621548411528510604654880830382288161038309181403129321619456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410196033080613472974404801001589827061319946989273110353072308704201420148623656835934516869818254509604714520159487058461572289845905230662727426978343007024348680536283152384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) + ((q11EdgeS002G003082P01LogUp - q11EdgeS002G003082P01LogDown) / q11EdgeS002G003082P01LogDown)) + ((q11EdgeS002G003082P01LogK : Rat) * L2.hi))) = N3.frac (1552881947031) 1099511627776 := root129_rup_cert (1552881947031 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G003082P01LogPositive.lo = N3.frac (1552881947029) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G003082P01LogPositive.hi = N3.frac (1552881947031) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552881947029 : Int) * 1099511627776 = (1552881947029 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) + ((q11EdgeS002G003082P01LogK : Rat) * L2.lo))) = q11EdgeS002G003082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552881947031 : Int) * 1099511627776 = (1552881947031 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P01LogY * q11EdgeS002G003082P01LogP6) / ((1 : Rat) - (q11EdgeS002G003082P01LogY ^ 2))))) + ((q11EdgeS002G003082P01LogUp - q11EdgeS002G003082P01LogDown) / q11EdgeS002G003082P01LogDown)) + ((q11EdgeS002G003082P01LogK : Rat) * L2.hi))) = q11EdgeS002G003082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G003082P01LogValue : QI := ⟨((1552881947029 : Rat) / 1099511627776), ((1552881947031 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P01LogValue_exact : logI q11EdgeS002G003082P01LogArgument = q11EdgeS002G003082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P01LogArgument q11EdgeS002G003082P01LogK q11EdgeS002G003082P01LogPositive q11EdgeS002G003082P01LogValue q11EdgeS002G003082P01LogK_exact q11EdgeS002G003082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P01LogArgument = N3.frac (1616946427208203423771724403855662153637169) (393844761277686341455160678120017506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393844761277686341455160678120017506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393844761277686341455160678120017506249999 rfl
  have hInt7 : (0 : Int) * 393844761277686341455160678120017506250000 < (1616946427208203423771724403855662153637169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616946427208203423771724403855662153637168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P01LogPositive.lo = N3.frac (1552881947029) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082P01LogPositive.hi = N3.frac (1552881947031) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082P01LogValue.lo = N3.frac (1552881947029) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082P01LogValue.hi = N3.frac (1552881947031) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1552881947029 : Int) * 1099511627776 = (1552881947029 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082P01LogPositive.lo = q11EdgeS002G003082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1552881947031 : Int) * 1099511627776 = (1552881947031 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082P01LogPositive.hi = q11EdgeS002G003082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P01AtanMagnitude : Rat := ((1268274961345844100487 : Rat) / 91788069112500000000)
def q11EdgeS002G003082P01AtanReduced : Rat := ((91788069112500000000 : Rat) / 1268274961345844100487)
def q11EdgeS002G003082P01AtanRatio : Rat := ((91788069112500000000 : Rat) / 1268274961345844100487)
def q11EdgeS002G003082P01AtanDown : Rat := ((39787133057 : Rat) / 549755813888)
def q11EdgeS002G003082P01AtanUp : Rat := ((79574266115 : Rat) / 1099511627776)
def q11EdgeS002G003082P01AtanIndex : Nat := 0
theorem q11EdgeS002G003082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P01AtanArgument = q11EdgeS002G003082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P01AtanArgument = N3.frac (1268274961345844100487) (91788069112500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt5 : (0 : Int) * 91788069112500000000 ≤ (1268274961345844100487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268274961345844100487 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P01AtanMagnitude = N3.frac (1268274961345844100487) (91788069112500000000) := rfl
  have hInt8 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268274961345844100487 : Int) * 91788069112500000000 = (1268274961345844100487 : Int) * 91788069112500000000 := rfl
  have hBridge11 : q11EdgeS002G003082P01AtanArgument = q11EdgeS002G003082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P01AtanMagnitude = q11EdgeS002G003082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P01AtanMagnitude = N3.frac (1268274961345844100487) (91788069112500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt5 : (1 : Int) * 91788069112500000000 < (1268274961345844100487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176486892233344100486 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91788069112500000000 * (1268274961345844100487 : Int) = (91788069112500000000 : Int) * 1 * (1268274961345844100487 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P01AtanMagnitude) = N3.frac (91788069112500000000) (1268274961345844100487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P01AtanReduced = N3.frac (91788069112500000000) (1268274961345844100487) := rfl
  have hInt14 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91788069112500000000 : Int) * 1268274961345844100487 = (91788069112500000000 : Int) * 1268274961345844100487 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P01AtanMagnitude) = q11EdgeS002G003082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P01AtanIndex_exact : atIdx q11EdgeS002G003082P01AtanReduced = q11EdgeS002G003082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P01AtanReduced = N3.frac (91788069112500000000) (1268274961345844100487) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1268274961345844100487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268274961345844100486 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91788069112500000000 : Int) * 8 < (1 : Int) * 1268274961345844100487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533970408445844100486 rfl
  have hBridge13 : q11EdgeS002G003082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P01AtanIndex]
theorem q11EdgeS002G003082P01AtanRatio_exact : (q11EdgeS002G003082P01AtanReduced - (q11EdgeS002G003082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P01AtanReduced * ((q11EdgeS002G003082P01AtanIndex : Rat) / 4)) = q11EdgeS002G003082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P01AtanReduced = N3.frac (91788069112500000000) (1268274961345844100487) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91788069112500000000 : Int) * 1 - (0 : Int) * 1268274961345844100487) * (1268274961345844100487 : Int) = (91788069112500000000 : Int) * 1268274961345844100487 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P01AtanReduced - ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (91788069112500000000) (1268274961345844100487) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91788069112500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1268274961345844100487 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P01AtanReduced * ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P01AtanReduced * ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91788069112500000000 : Int) * 1 * (1268274961345844100487 : Int) = (91788069112500000000 : Int) * 1268274961345844100487 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P01AtanReduced - ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P01AtanReduced * ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91788069112500000000) (1268274961345844100487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P01AtanRatio = N3.frac (91788069112500000000) (1268274961345844100487) := rfl
  have hInt35 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1268274961345844100487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91788069112500000000 : Int) * 1268274961345844100487 = (91788069112500000000 : Int) * 1268274961345844100487 := rfl
  have hBridge38 : ((q11EdgeS002G003082P01AtanReduced - ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P01AtanReduced * ((q11EdgeS002G003082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P01AtanDown_exact : rdn q11EdgeS002G003082P01AtanRatio = q11EdgeS002G003082P01AtanDown := by
  have hBridge1 : q11EdgeS002G003082P01AtanRatio = N3.frac (91788069112500000000) (1268274961345844100487) := rfl
  have hInt2 : 0 < (1268274961345844100487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79574266114 : Int) * 1268274961345844100487 ≤ (91788069112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 443600628690505002482 rfl
  have hInt4 : (91788069112500000000 : Int) * 1099511627776 < ((79574266114 : Int)+1) * 1268274961345844100487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824674332655339098004 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P01AtanRatio) = N3.frac (79574266114) 1099511627776 := root129_rdn_cert (79574266114 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79574266114 : Int) * 549755813888 = (39787133057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P01AtanRatio) = q11EdgeS002G003082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P01AtanUp_exact : rup q11EdgeS002G003082P01AtanRatio = q11EdgeS002G003082P01AtanUp := by
  have hBridge1 : q11EdgeS002G003082P01AtanRatio = N3.frac (91788069112500000000) (1268274961345844100487) := rfl
  have hInt2 : 0 < (1268274961345844100487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79574266115 : Int)-1) * 1268274961345844100487 < (91788069112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443600628690505002481 rfl
  have hInt4 : (91788069112500000000 : Int) * 1099511627776 ≤ (79574266115 : Int) * 1268274961345844100487 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 824674332655339098005 rfl
  have hBridge5 : (rup q11EdgeS002G003082P01AtanRatio) = N3.frac (79574266115) 1099511627776 := root129_rup_cert (79574266115 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P01AtanUp = N3.frac (79574266115) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79574266115 : Int) * 1099511627776 = (79574266115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P01AtanRatio) = q11EdgeS002G003082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P01AtanH0 : Rat := ((1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G003082P01AtanH1 : Rat := ((1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G003082P01AtanH2 : Rat := ((2722907831226341811471028681298130565810147209902566605780242207774484691 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G003082P01AtanH3 : Rat := ((9006359589559016226172812491025917517358378327615 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G003082P01AtanH4 : Rat := ((3310298860328171430954743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G003082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P01AtanP1 : Rat := ((1583015956895422165249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G003082P01AtanP2 : Rat := ((2505939519785529086692252280107207463232001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G003082P01AtanP3 : Rat := ((3966942246835344032925340351890136772864693869386006891046933249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G003082P01AtanP4 : Rat := ((6279732876822928124949239905716581475916896083218690324684403162597200846300750464001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G003082P01AtanP5 : Rat := ((9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G003082P01AtanP6 : Rat := ((15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G003082P01AtanH6_exact : hsum (-q11EdgeS002G003082P01AtanDown ^ 2) 6 0 = q11EdgeS002G003082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge8 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (-1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P01AtanH5_exact : hsum (-q11EdgeS002G003082P01AtanDown ^ 2) 5 1 = q11EdgeS002G003082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge8 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (-1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1583015956895422165249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH6)) = q11EdgeS002G003082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P01AtanDown ^ 2) 5 0 q11EdgeS002G003082P01AtanH6 q11EdgeS002G003082P01AtanH5 q11EdgeS002G003082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1bfdf4237bd03ce6 : q11EdgeS002G003082P01AtanH4 = N3.frac (3310298860328171430954743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanH4_exact : hsum (-q11EdgeS002G003082P01AtanDown ^ 2) 4 2 = q11EdgeS002G003082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge8 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (-1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P01AtanH4 = N3.frac (3310298860328171430954743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1bfdf4237bd03ce6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1583015956895422165249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1583015956895422165249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH5) = N3.frac (-1583015956895422165249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1583015956895422165249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310298860328171430954743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH5)) = N3.frac (3310298860328171430954743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310298860328171430954743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310298860328171430954743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH5)) = q11EdgeS002G003082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P01AtanDown ^ 2) 4 1 q11EdgeS002G003082P01AtanH5 q11EdgeS002G003082P01AtanH4 q11EdgeS002G003082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee25325251b4a218 : q11EdgeS002G003082P01AtanH3 = N3.frac (9006359589559016226172812491025917517358378327615) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanH3_exact : hsum (-q11EdgeS002G003082P01AtanDown ^ 2) 3 3 = q11EdgeS002G003082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge8 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (-1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P01AtanH3 = N3.frac (9006359589559016226172812491025917517358378327615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee25325251b4a218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P01AtanH4 = N3.frac (3310298860328171430954743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1bfdf4237bd03ce6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1583015956895422165249 : Int) * (3310298860328171430954743 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5240255917992225744641058772297666680386326007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH4) = N3.frac (-5240255917992225744641058772297666680386326007) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5240255917992225744641058772297666680386326007 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006359589559016226172812491025917517358378327615 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH4)) = N3.frac (9006359589559016226172812491025917517358378327615) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006359589559016226172812491025917517358378327615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006359589559016226172812491025917517358378327615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH4)) = q11EdgeS002G003082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P01AtanDown ^ 2) 3 2 q11EdgeS002G003082P01AtanH4 q11EdgeS002G003082P01AtanH3 q11EdgeS002G003082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2de747ae183bd95c : q11EdgeS002G003082P01AtanH2 = N3.frac (2722907831226341811471028681298130565810147209902566605780242207774484691) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanH2_exact : hsum (-q11EdgeS002G003082P01AtanDown ^ 2) 2 4 = q11EdgeS002G003082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge8 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (-1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P01AtanH2 = N3.frac (2722907831226341811471028681298130565810147209902566605780242207774484691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2de747ae183bd95c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P01AtanH3 = N3.frac (9006359589559016226172812491025917517358378327615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee25325251b4a218
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1583015956895422165249 : Int) * (9006359589559016226172812491025917517358378327615 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2036744420544289670626928032714302672098388615381294012823476970007305 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH3) = N3.frac (-2036744420544289670626928032714302672098388615381294012823476970007305) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2036744420544289670626928032714302672098388615381294012823476970007305 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2722907831226341811471028681298130565810147209902566605780242207774484691 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH3)) = N3.frac (2722907831226341811471028681298130565810147209902566605780242207774484691) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2722907831226341811471028681298130565810147209902566605780242207774484691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2722907831226341811471028681298130565810147209902566605780242207774484691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH3)) = q11EdgeS002G003082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P01AtanDown ^ 2) 2 3 q11EdgeS002G003082P01AtanH3 q11EdgeS002G003082P01AtanH2 q11EdgeS002G003082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a7aad8db90f1a4f : q11EdgeS002G003082P01AtanH1 = N3.frac (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanH1_exact : hsum (-q11EdgeS002G003082P01AtanDown ^ 2) 1 5 = q11EdgeS002G003082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge8 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (-1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P01AtanH1 = N3.frac (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a7aad8db90f1a4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P01AtanH2 = N3.frac (2722907831226341811471028681298130565810147209902566605780242207774484691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2de747ae183bd95c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1583015956895422165249 : Int) * (2722907831226341811471028681298130565810147209902566605780242207774484691 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-4310406545986806161078731874061348926290124323318275646849277528921861592279818819510422703059 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH2) = N3.frac (-4310406545986806161078731874061348926290124323318275646849277528921861592279818819510422703059) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-4310406545986806161078731874061348926290124323318275646849277528921861592279818819510422703059 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH2)) = N3.frac (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH2)) = q11EdgeS002G003082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P01AtanDown ^ 2) 1 4 q11EdgeS002G003082P01AtanH2 q11EdgeS002G003082P01AtanH1 q11EdgeS002G003082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c80710720d52e79e : q11EdgeS002G003082P01AtanH0 = N3.frac (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanH0_exact : hsum (-q11EdgeS002G003082P01AtanDown ^ 2) 0 6 = q11EdgeS002G003082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge8 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (-1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P01AtanH0 = N3.frac (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c80710720d52e79e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P01AtanH1 = N3.frac (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a7aad8db90f1a4f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1583015956895422165249 : Int) * (1372399987699912270382587602180532787438734274851868079983079883762743196039773660687476859892781 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2172531079772042232389778811212883919468588431859425620340109270930005502463968465490682411767708331997413369004167469 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH1) = N3.frac (-2172531079772042232389778811212883919468588431859425620340109270930005502463968465490682411767708331997413369004167469) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2172531079772042232389778811212883919468588431859425620340109270930005502463968465490682411767708331997413369004167469 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH1)) = N3.frac (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P01AtanDown ^ 2)) * q11EdgeS002G003082P01AtanH1)) = q11EdgeS002G003082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P01AtanDown ^ 2) 0 5 q11EdgeS002G003082P01AtanH1 q11EdgeS002G003082P01AtanH0 q11EdgeS002G003082P01AtanH1_exact hBridge33
theorem q11EdgeS002G003082P01AtanP0_exact : (q11EdgeS002G003082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d09f806e8ea280d1 : q11EdgeS002G003082P01AtanP1 = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanP1_exact : (q11EdgeS002G003082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P01AtanP1 = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d09f806e8ea280d1
  have hBridge2 : q11EdgeS002G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge10 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1583015956895422165249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01AtanP0 * (q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1583015956895422165249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1583015956895422165249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P01AtanP0 * (q11EdgeS002G003082P01AtanDown ^ 2)) = q11EdgeS002G003082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01AtanDown ^ 2) 0 q11EdgeS002G003082P01AtanP0 q11EdgeS002G003082P01AtanP1 q11EdgeS002G003082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_472b64e7a2edc27f : q11EdgeS002G003082P01AtanP2 = N3.frac (2505939519785529086692252280107207463232001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanP2_exact : (q11EdgeS002G003082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P01AtanP2 = N3.frac (2505939519785529086692252280107207463232001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_472b64e7a2edc27f
  have hBridge2 : q11EdgeS002G003082P01AtanP1 = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d09f806e8ea280d1
  have hBridge3 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge10 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1583015956895422165249 : Int) * (1583015956895422165249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2505939519785529086692252280107207463232001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01AtanP1 * (q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (2505939519785529086692252280107207463232001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2505939519785529086692252280107207463232001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2505939519785529086692252280107207463232001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P01AtanP1 * (q11EdgeS002G003082P01AtanDown ^ 2)) = q11EdgeS002G003082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01AtanDown ^ 2) 1 q11EdgeS002G003082P01AtanP1 q11EdgeS002G003082P01AtanP2 q11EdgeS002G003082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_88bddd6a1ed5da39 : q11EdgeS002G003082P01AtanP3 = N3.frac (3966942246835344032925340351890136772864693869386006891046933249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanP3_exact : (q11EdgeS002G003082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P01AtanP3 = N3.frac (3966942246835344032925340351890136772864693869386006891046933249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88bddd6a1ed5da39
  have hBridge2 : q11EdgeS002G003082P01AtanP2 = N3.frac (2505939519785529086692252280107207463232001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_472b64e7a2edc27f
  have hBridge3 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge10 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2505939519785529086692252280107207463232001 : Int) * (1583015956895422165249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3966942246835344032925340351890136772864693869386006891046933249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01AtanP2 * (q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (3966942246835344032925340351890136772864693869386006891046933249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3966942246835344032925340351890136772864693869386006891046933249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3966942246835344032925340351890136772864693869386006891046933249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P01AtanP2 * (q11EdgeS002G003082P01AtanDown ^ 2)) = q11EdgeS002G003082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01AtanDown ^ 2) 2 q11EdgeS002G003082P01AtanP2 q11EdgeS002G003082P01AtanP3 q11EdgeS002G003082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_49dc85737b2a4f44 : q11EdgeS002G003082P01AtanP4 = N3.frac (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanP4_exact : (q11EdgeS002G003082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P01AtanP4 = N3.frac (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49dc85737b2a4f44
  have hBridge2 : q11EdgeS002G003082P01AtanP3 = N3.frac (3966942246835344032925340351890136772864693869386006891046933249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_88bddd6a1ed5da39
  have hBridge3 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge10 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3966942246835344032925340351890136772864693869386006891046933249 : Int) * (1583015956895422165249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01AtanP3 * (q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P01AtanP3 * (q11EdgeS002G003082P01AtanDown ^ 2)) = q11EdgeS002G003082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01AtanDown ^ 2) 3 q11EdgeS002G003082P01AtanP3 q11EdgeS002G003082P01AtanP4 q11EdgeS002G003082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fc38ca7ef9d7422c : q11EdgeS002G003082P01AtanP5 = N3.frac (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanP5_exact : (q11EdgeS002G003082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P01AtanP5 = N3.frac (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fc38ca7ef9d7422c
  have hBridge2 : q11EdgeS002G003082P01AtanP4 = N3.frac (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49dc85737b2a4f44
  have hBridge3 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge10 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6279732876822928124949239905716581475916896083218690324684403162597200846300750464001 : Int) * (1583015956895422165249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01AtanP4 * (q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P01AtanP4 * (q11EdgeS002G003082P01AtanDown ^ 2)) = q11EdgeS002G003082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01AtanDown ^ 2) 4 q11EdgeS002G003082P01AtanP4 q11EdgeS002G003082P01AtanP5 q11EdgeS002G003082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3b01b1845660ca1 : q11EdgeS002G003082P01AtanP6 = N3.frac (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanP6_exact : (q11EdgeS002G003082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P01AtanP6 = N3.frac (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3b01b1845660ca1
  have hBridge2 : q11EdgeS002G003082P01AtanP5 = N3.frac (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fc38ca7ef9d7422c
  have hBridge3 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39787133057 : Int) * (39787133057 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1583015956895422165249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P01AtanDown ^ 2) = (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanDown) := pow_two q11EdgeS002G003082P01AtanDown
  have hBridge10 : (q11EdgeS002G003082P01AtanDown ^ 2) = N3.frac (1583015956895422165249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9940917349051489818185926570431632104743974227816921859817237854443146453062840551509139832285416847701249 : Int) * (1583015956895422165249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P01AtanP5 * (q11EdgeS002G003082P01AtanDown ^ 2)) = N3.frac (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P01AtanP5 * (q11EdgeS002G003082P01AtanDown ^ 2)) = q11EdgeS002G003082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P01AtanDown ^ 2) 5 q11EdgeS002G003082P01AtanP5 q11EdgeS002G003082P01AtanP6 q11EdgeS002G003082P01AtanP5_exact hBridge19
def q11EdgeS002G003082P01AtanSeries : QI := ⟨((194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Rat) / (6435 * 2 ^ 507)), ((194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G003082P01AtanShifted : QI := ⟨((194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Rat) / (6435 * 2 ^ 507)), ((194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G003082P01AtanPositive : QI := ⟨((77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853 : Rat) / (122737884521484375 * 2 ^ 507)), ((77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G003082P01AtanValue : QI := ⟨((823836527697 : Rat) / 549755813888), ((411918263849 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_256597e1615d2d1f : q11EdgeS002G003082P01AtanSeries.lo = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3cb55f0e2d35fc0 : q11EdgeS002G003082P01AtanSeries.hi = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanSeries_exact : atser q11EdgeS002G003082P01AtanRatio = q11EdgeS002G003082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P01AtanRatio q11EdgeS002G003082P01AtanDown q11EdgeS002G003082P01AtanUp q11EdgeS002G003082P01AtanH0 q11EdgeS002G003082P01AtanP6 q11EdgeS002G003082P01AtanSeries
    q11EdgeS002G003082P01AtanDown_exact q11EdgeS002G003082P01AtanUp_exact q11EdgeS002G003082P01AtanH0_exact q11EdgeS002G003082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P01AtanDown = N3.frac (39787133057) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G003082P01AtanUp = N3.frac (79574266115) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P01AtanH0 = N3.frac (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c80710720d52e79e
  have hBridge7 : q11EdgeS002G003082P01AtanP6 = N3.frac (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3b01b1845660ca1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39787133057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39787133057 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (39787133057 : Int) * (1246083025222005059212610211561336801425457551656485924820261825775574460218567663704113272542986419168756561363915763411 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (49578071124577002255219286139667827035105466874862056247871456071710533269327104937753184252867505411611292644227901877373189177427 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanH0) = N3.frac (49578071124577002255219286139667827035105466874862056247871456071710533269327104937753184252867505411611292644227901877373189177427) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39787133057 : Int) * (15736630789727047585008894865026951135886787217237798918753163745510497497083210955892751268837734119260819758064240447861696001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (626115423099753030976519418523351360734564890700487069590242858482334650306715183702905052955052505145418942200996483452714569925471805057 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanP6) = N3.frac (626115423099753030976519418523351360734564890700487069590242858482334650306715183702905052955052505145418942200996483452714569925471805057) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (626115423099753030976519418523351360734564890700487069590242858482334650306715183702905052955052505145418942200996483452714569925471805057 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (626115423099753030976519418523351360734564890700487069590242858482334650306715183702905052955052505145418942200996483452714569925471805057 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanP6) / (13 : Rat)) = N3.frac (626115423099753030976519418523351360734564890700487069590242858482334650306715183702905052955052505145418942200996483452714569925471805057) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((49578071124577002255219286139667827035105466874862056247871456071710533269327104937753184252867505411611292644227901877373189177427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (626115423099753030976519418523351360734564890700487069590242858482334650306715183702905052955052505145418942200996483452714569925471805057 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanH0) - ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanP6) / (13 : Rat))) = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((49578071124577002255219286139667827035105466874862056247871456071710533269327104937753184252867505411611292644227901877373189177427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (626115423099753030976519418523351360734564890700487069590242858482334650306715183702905052955052505145418942200996483452714569925471805057 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (194792683374873115288165145908448763546594242776666385640138876422327198595142217360209052429006547998844136010078158159348489479051594046356016620077742959 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanH0) + ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanP6) / (13 : Rat))) = N3.frac (194792683374873115288165145908448763546594242776666385640138876422327198595142217360209052429006547998844136010078158159348489479051594046356016620077742959) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((79574266115 : Int) * 549755813888 - (39787133057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G003082P01AtanUp - q11EdgeS002G003082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((194792683374873115288165145908448763546594242776666385640138876422327198595142217360209052429006547998844136010078158159348489479051594046356016620077742959 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanH0) + ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P01AtanUp - q11EdgeS002G003082P01AtanDown)) = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P01AtanSeries.lo = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_256597e1615d2d1f
  have hBridge52 : q11EdgeS002G003082P01AtanSeries.hi = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3cb55f0e2d35fc0
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanH0) - ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanP6) / (13 : Rat))) = q11EdgeS002G003082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanH0) + ((q11EdgeS002G003082P01AtanDown * q11EdgeS002G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P01AtanUp - q11EdgeS002G003082P01AtanDown)) = q11EdgeS002G003082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_edc8fb09891beff1 : q11EdgeS002G003082P01AtanShifted.lo = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcc7a5c75a01a2d6 : q11EdgeS002G003082P01AtanShifted.hi = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanShifted_exact : atanS q11EdgeS002G003082P01AtanReduced = q11EdgeS002G003082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P01AtanReduced q11EdgeS002G003082P01AtanRatio q11EdgeS002G003082P01AtanIndex q11EdgeS002G003082P01AtanSeries q11EdgeS002G003082P01AtanShifted
    q11EdgeS002G003082P01AtanIndex_exact q11EdgeS002G003082P01AtanRatio_exact q11EdgeS002G003082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P01AtanSeries.lo = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_256597e1615d2d1f
  have hBridge5 : q11EdgeS002G003082P01AtanSeries.hi = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3cb55f0e2d35fc0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P01AtanSeries.lo) = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P01AtanSeries.hi) = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P01AtanShifted.lo = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edc8fb09891beff1
  have hBridge17 : q11EdgeS002G003082P01AtanShifted.hi = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcc7a5c75a01a2d6
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P01AtanSeries.lo) = q11EdgeS002G003082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P01AtanSeries.hi) = q11EdgeS002G003082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_82f262f1885c4664 : q11EdgeS002G003082P01AtanPositive.lo = N3.frac (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9da1d104a4f1c04 : q11EdgeS002G003082P01AtanPositive.hi = N3.frac (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P01AtanPositive_exact : atanP q11EdgeS002G003082P01AtanMagnitude = q11EdgeS002G003082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P01AtanMagnitude q11EdgeS002G003082P01AtanReduced q11EdgeS002G003082P01AtanShifted q11EdgeS002G003082P01AtanPositive
    q11EdgeS002G003082P01AtanReduced_exact q11EdgeS002G003082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P01AtanMagnitude = N3.frac (1268274961345844100487) (91788069112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt7 : (1 : Int) * 91788069112500000000 < (1268274961345844100487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176486892233344100486 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P01AtanShifted.lo = N3.frac (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edc8fb09891beff1
  have hBridge24 : q11EdgeS002G003082P01AtanShifted.hi = N3.frac (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcc7a5c75a01a2d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (194792683377325318891837437169305767718190803467278230006355806275327525137523719696550018220690406613738370731075898186419565116055037371978113802200054639 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P01AtanShifted.hi) = N3.frac (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (194792683374872495433896277152948096792369904658819258420897082940128304254712319848905248780974682122841710508098064194595710492532975858931790402990736529 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P01AtanShifted.lo) = N3.frac (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P01AtanPositive.lo = N3.frac (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82f262f1885c4664
  have hBridge46 : q11EdgeS002G003082P01AtanPositive.hi = N3.frac (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9da1d104a4f1c04
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P01AtanShifted.hi) = q11EdgeS002G003082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P01AtanShifted.lo) = q11EdgeS002G003082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P01AtanValue_exact : atanI q11EdgeS002G003082P01AtanArgument = q11EdgeS002G003082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P01AtanArgument q11EdgeS002G003082P01AtanMagnitude q11EdgeS002G003082P01AtanPositive q11EdgeS002G003082P01AtanValue
    q11EdgeS002G003082P01AtanMagnitude_exact q11EdgeS002G003082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P01AtanArgument = N3.frac (1268274961345844100487) (91788069112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt7 : (0 : Int) * 91788069112500000000 ≤ (1268274961345844100487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268274961345844100487 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P01AtanPositive.lo = N3.frac (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82f262f1885c4664
  have hBridge10 : q11EdgeS002G003082P01AtanPositive.hi = N3.frac (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9da1d104a4f1c04
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1647673055394 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35495120917681900589885255621338195731080684253885007675599969907180614698734054909187625678598636338130153412308355748741667299681346412427780601670375106028751896444928 rfl
  have hInt13 : (77065082628490335840831587065240504812083485133476034938408635641407713975616869456327071831596982039333827814809855525262441471579611152968395863988676741547341203027853 : Int) * 1099511627776 < ((1647673055394 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15931316000803629033002624503382508723299422109120661075193438182903909177887236010426248940828104997968371520213248394188784472468977084393921241683224893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P01AtanPositive.lo) = N3.frac (1647673055394) 1099511627776 := root129_rdn_cert (1647673055394 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1647673055396 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35508120486598393908061628972703589565642167934783087924505616525894602058089409655009928385116519042417077988185526608443346647013086962372607947321023887170034410192895 rfl
  have hInt17 : (77065082628537119735779064251365633397961537258565179758315780987813181560452291724584439668870174181395593862692180462560912280437204782986452423524044564437638677088371 : Int) * 1099511627776 ≤ (1647673055396 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15918316431887135714826251152017114888737938428222580826287791564189921818531881264603946234310222293681446944336077534487105125137236534449093896032576112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G003082P01AtanPositive.hi) = N3.frac (1647673055396) 1099511627776 := root129_rup_cert (1647673055396 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P01AtanValue.lo = N3.frac (823836527697) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082P01AtanValue.hi = N3.frac (411918263849) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647673055394 : Int) * 549755813888 = (823836527697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P01AtanPositive.lo) = q11EdgeS002G003082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647673055396 : Int) * 274877906944 = (411918263849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P01AtanPositive.hi) = q11EdgeS002G003082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P01 : EV := ⟨⟨((-102978742551 : Rat) / 274877906944), ((-411914970201 : Rat) / 1099511627776)⟩, ⟨((1552881947029 : Rat) / 2199023255552), ((1552881947031 : Rat) / 2199023255552)⟩, ⟨((823836527697 : Rat) / 549755813888), ((411918263849 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G003082P01AtU_exact : edge q11EdgeS002G003082P01U q11EdgeS002G003082Y = q11EdgeS002G003082P01 := by
  refine q11Edge082_exact q11EdgeS002G003082P01U q11EdgeS002G003082Y q11EdgeS002G003082P01LogArgument q11EdgeS002G003082P01AtanArgument q11EdgeS002G003082P01LogValue q11EdgeS002G003082P01AtanValue q11EdgeS002G003082P01
    q11EdgeS002G003082P01LogArgument_exact q11EdgeS002G003082P01AtanArgument_exact q11EdgeS002G003082P01LogValue_exact q11EdgeS002G003082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P01U = N3.frac (1268274961345844100487) (627570522951553502500) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (627570522951553502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627570522951553502499 rfl
  have hInt18 : (0 : Int) * 627570522951553502500 ≤ (1268274961345844100487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268274961345844100487 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P01LogValue.lo = N3.frac (1552881947029) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082P01LogValue.hi = N3.frac (1552881947031) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1552881947029 : Int) * (2199023255552 : Int) = (1552881947029 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.lo) = N3.frac (1552881947029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1552881947031 : Int) * (2199023255552 : Int) = (1552881947031 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.hi) = N3.frac (1552881947031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P01AtanValue.lo = N3.frac (823836527697) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082P01AtanValue.hi = N3.frac (411918263849) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1552881947029 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646141308523 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.lo) - (1 : Rat)) = N3.frac (-646141308523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1268274961345844100487 : Int) * (-646141308523 : Int) * (1380042174469396319043458170880000 : Int) = (-819484843090960952236630081550701 : Int) * 627570522951553502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.lo) - (1 : Rat))) = N3.frac (-819484843090960952236630081550701) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (823836527697 : Int) * (2156315897608431748505403392 : Int) = (472614775885339102868203125 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.lo) = N3.frac (472614775885339102868203125) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-819484843090960952236630081550701 : Int) * 2156315897608431748505403392 + (472614775885339102868203125 : Int) * 1380042174469396319043458170880000) * (1380042174469396319043458170880000 : Int) = (-517011386524343926400980081550701 : Int) * 1380042174469396319043458170880000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.lo)) = N3.frac (-517011386524343926400980081550701) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1552881947031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646141308521 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.hi) - (1 : Rat)) = N3.frac (-646141308521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1268274961345844100487 : Int) * (-646141308521 : Int) * (1380042174469396319043458170880000 : Int) = (-819484843088424402313938393349727 : Int) * 627570522951553502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.hi) - (1 : Rat))) = N3.frac (-819484843088424402313938393349727) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (411918263849 : Int) * (1078157948804215874252701696 : Int) = (236307387942956389150078125 : Int) * 251028209180621401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.hi) = N3.frac (236307387942956389150078125) (1078157948804215874252701696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-819484843088424402313938393349727 : Int) * 1078157948804215874252701696 + (236307387942956389150078125 : Int) * 1380042174469396319043458170880000) * (1380042174469396319043458170880000 : Int) = (-517011386521440224201838393349727 : Int) * 1380042174469396319043458170880000 * 1078157948804215874252701696 := rfl
  have hBridge77 : ((q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.hi)) = N3.frac (-517011386521440224201838393349727) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380042174469396319043458170880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-411914970204 : Int) * 1380042174469396319043458170880000 ≤ (-517011386524343926400980081550701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716652701052599491591057675649024 rfl
  have hInt80 : (-517011386524343926400980081550701 : Int) * 1099511627776 < ((-411914970204 : Int)+1) * 1380042174469396319043458170880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663389473416796827452400495230975 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.lo))) = N3.frac (-411914970204) 1099511627776 := root129_rdn_cert (-411914970204 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1380042174469396319043458170880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-411914970201 : Int)-1) * 1380042174469396319043458170880000 < (-517011386521440224201838393349727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149222683668835357417717102542847 rfl
  have hInt84 : (-517011386521440224201838393349727 : Int) * 1099511627776 ≤ (-411914970201 : Int) * 1380042174469396319043458170880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230819490800560961625741068337152 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.hi))) = N3.frac (-411914970201) 1099511627776 := root129_rup_cert (-411914970201 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P01.g.lo = N3.frac (-102978742551) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-411914970204 : Int) * 274877906944 = (-102978742551 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.lo))) = q11EdgeS002G003082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P01.g.hi = N3.frac (-411914970201) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-411914970201 : Int) * 1099511627776 = (-411914970201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P01AtanValue.hi))) = q11EdgeS002G003082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P01.l.lo = N3.frac (1552881947029) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1552881947029 : Int) * 2199023255552 = (1552881947029 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.lo) = q11EdgeS002G003082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P01.l.hi = N3.frac (1552881947031) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1552881947031 : Int) * 2199023255552 = (1552881947031 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P01LogValue.hi) = q11EdgeS002G003082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P01.a.lo = N3.frac (823836527697) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823836527697 : Int) * 549755813888 = (823836527697 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082P01AtanValue.lo = q11EdgeS002G003082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P01.a.hi = N3.frac (411918263849) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411918263849 : Int) * 274877906944 = (411918263849 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G003082P01AtanValue.hi = q11EdgeS002G003082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P01_exact : edge (q11EdgeS002G003082X - pinnedEdge 1) q11EdgeS002G003082Y = q11EdgeS002G003082P01 := by
  rw [q11EdgeS002G003082P01U_exact]
  exact q11EdgeS002G003082P01AtU_exact

end Li2Lean.P0.Q11Data
end
