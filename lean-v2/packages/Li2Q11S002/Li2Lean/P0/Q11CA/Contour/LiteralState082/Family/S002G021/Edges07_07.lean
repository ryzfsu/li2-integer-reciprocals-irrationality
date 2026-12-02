/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082P07U : Rat := ((796025159628183064787 : Rat) / 628803199789693330625)
def q11EdgeS002G021082P07LogArgument : Rat := ((646121279771781076407573477651188239355369 : Rat) / 395393464065756986675544895183605562890625)
def q11EdgeS002G021082P07AtanArgument : Rat := ((796025159628183064787 : Rat) / 111647772081250000000)
theorem q11EdgeS002G021082P07U_exact : q11EdgeS002G021082X - pinnedEdge 7 = q11EdgeS002G021082P07U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (36 : Int) * 5030425598317546645000) * (628803199789693330625 : Int) = (796025159628183064787 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 7) = N3.frac (796025159628183064787) (628803199789693330625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P07U = N3.frac (796025159628183064787) (628803199789693330625) := rfl
  have hInt9 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (796025159628183064787 : Int) * 628803199789693330625 = (796025159628183064787 : Int) * 628803199789693330625 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 7) = q11EdgeS002G021082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P07LogArgument_exact : q11EdgeS002G021082P07U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P07LogArgument := by
  have hBridge1 : q11EdgeS002G021082P07U = N3.frac (796025159628183064787) (628803199789693330625) := rfl
  have hInt2 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (796025159628183064787 : Int) * (796025159628183064787 : Int) * (395393464065756986675544895183605562890625 : Int) = (633656054761074329450971915151188239355369 : Int) * 628803199789693330625 * 628803199789693330625 := rfl
  have hBridge6 : (q11EdgeS002G021082P07U * q11EdgeS002G021082P07U) = N3.frac (633656054761074329450971915151188239355369) (395393464065756986675544895183605562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07U ^ 2) = (q11EdgeS002G021082P07U * q11EdgeS002G021082P07U) := pow_two q11EdgeS002G021082P07U
  have hBridge8 : (q11EdgeS002G021082P07U ^ 2) = N3.frac (633656054761074329450971915151188239355369) (395393464065756986675544895183605562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((633656054761074329450971915151188239355369 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 395393464065756986675544895183605562890625) * (395393464065756986675544895183605562890625 : Int) = (646121279771781076407573477651188239355369 : Int) * 395393464065756986675544895183605562890625 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P07U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (646121279771781076407573477651188239355369) (395393464065756986675544895183605562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P07LogArgument = N3.frac (646121279771781076407573477651188239355369) (395393464065756986675544895183605562890625) := rfl
  have hInt23 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646121279771781076407573477651188239355369 : Int) * 395393464065756986675544895183605562890625 = (646121279771781076407573477651188239355369 : Int) * 395393464065756986675544895183605562890625 := rfl
  have hBridge26 : ((q11EdgeS002G021082P07U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P07AtanArgument_exact : q11EdgeS002G021082P07U / q11EdgeS002G021082Y = q11EdgeS002G021082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P07U = N3.frac (796025159628183064787) (628803199789693330625) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (111647772081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (796025159628183064787 : Int) * 1006085119663509329 * (111647772081250000000 : Int) = (796025159628183064787 : Int) * 628803199789693330625 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P07U / q11EdgeS002G021082Y) = N3.frac (796025159628183064787) (111647772081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P07AtanArgument = N3.frac (796025159628183064787) (111647772081250000000) := rfl
  have hInt10 : (111647772081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (111647772081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (796025159628183064787 : Int) * 111647772081250000000 = (796025159628183064787 : Int) * 111647772081250000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P07U / q11EdgeS002G021082Y) = q11EdgeS002G021082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P07LogK : Int := 1
def q11EdgeS002G021082P07LogDown : Rat := ((112296029877 : Rat) / 137438953472)
def q11EdgeS002G021082P07LogUp : Rat := ((898368239017 : Rat) / 1099511627776)
def q11EdgeS002G021082P07LogY : Rat := ((-25142923595 : Rat) / 249734983349)
theorem q11EdgeS002G021082P07LogK_exact : logRed q11EdgeS002G021082P07LogArgument = q11EdgeS002G021082P07LogK := by
  have hBridge1 : q11EdgeS002G021082P07LogArgument = N3.frac (646121279771781076407573477651188239355369) (395393464065756986675544895183605562890625) := rfl
  have hInt2 : (395393464065756986675544895183605562890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-82576236265723949878450917014138982420896 : Int) * 646121279771781076407573477651188239355369 + (134939669730790726481895265136778661126433 : Int) * 395393464065756986675544895183605562890625 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P07LogArgument.num = (646121279771781076407573477651188239355369 : Int) ∧ q11EdgeS002G021082P07LogArgument.den = (395393464065756986675544895183605562890625 : Nat) := N3.canonical hInt2 (-82576236265723949878450917014138982420896) (134939669730790726481895265136778661126433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 646121279771781076407573477651188239355369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (646121279771781076407573477651188239355369 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 646121279771781076407573477651188239355369 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395393464065756986675544895183605562890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395393464065756986675544895183605562890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395393464065756986675544895183605562890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646121279771781076407573477651188239355369 : Int) * 1 * (395393464065756986675544895183605562890625 : Int) = (646121279771781076407573477651188239355369 : Int) * 395393464065756986675544895183605562890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P07LogArgument / pow2z (0 : Int)) = N3.frac (646121279771781076407573477651188239355369) (395393464065756986675544895183605562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (395393464065756986675544895183605562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395393464065756986675544895183605562890624 rfl
  have hInt41 : (4 : Int) * 395393464065756986675544895183605562890625 < (646121279771781076407573477651188239355369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356789983052315282520540852219142466503606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G021082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 646121279771781076407573477651188239355369 : Int) - (Nat.log2 395393464065756986675544895183605562890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G021082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G021082P07LogDown_exact : rdn (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK) = q11EdgeS002G021082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogArgument = N3.frac (646121279771781076407573477651188239355369) (395393464065756986675544895183605562890625) := rfl
  have hInt10 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790786928131513973351089790367211125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646121279771781076407573477651188239355369 : Int) * 1 * (790786928131513973351089790367211125781250 : Int) = (646121279771781076407573477651188239355369 : Int) * 395393464065756986675544895183605562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK) = N3.frac (646121279771781076407573477651188239355369) (790786928131513973351089790367211125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790786928131513973351089790367211125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898368239016 : Int) * 790786928131513973351089790367211125781250 ≤ (646121279771781076407573477651188239355369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202953618188857549895079139024834383879344 rfl
  have hInt18 : (646121279771781076407573477651188239355369 : Int) * 1099511627776 < ((898368239016 : Int)+1) * 790786928131513973351089790367211125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587833309942656423456010651342376741901905 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK)) = N3.frac (898368239016) 1099511627776 := root129_rdn_cert (898368239016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P07LogDown = N3.frac (112296029877) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898368239016 : Int) * 137438953472 = (112296029877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK)) = q11EdgeS002G021082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P07LogUp_exact : rup (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK) = q11EdgeS002G021082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogArgument = N3.frac (646121279771781076407573477651188239355369) (395393464065756986675544895183605562890625) := rfl
  have hInt10 : (395393464065756986675544895183605562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790786928131513973351089790367211125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646121279771781076407573477651188239355369 : Int) * 1 * (790786928131513973351089790367211125781250 : Int) = (646121279771781076407573477651188239355369 : Int) * 395393464065756986675544895183605562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK) = N3.frac (646121279771781076407573477651188239355369) (790786928131513973351089790367211125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790786928131513973351089790367211125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898368239017 : Int)-1) * 790786928131513973351089790367211125781250 < (646121279771781076407573477651188239355369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202953618188857549895079139024834383879343 rfl
  have hInt18 : (646121279771781076407573477651188239355369 : Int) * 1099511627776 ≤ (898368239017 : Int) * 790786928131513973351089790367211125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587833309942656423456010651342376741901906 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK)) = N3.frac (898368239017) 1099511627776 := root129_rup_cert (898368239017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P07LogUp = N3.frac (898368239017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898368239017 : Int) * 1099511627776 = (898368239017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P07LogArgument / pow2z q11EdgeS002G021082P07LogK)) = q11EdgeS002G021082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P07LogY_exact : logCoordinate q11EdgeS002G021082P07LogDown = q11EdgeS002G021082P07LogY := by
  have hBridge1 : q11EdgeS002G021082P07LogDown = N3.frac (112296029877) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((112296029877 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-25142923595 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P07LogDown - (1 : Rat)) = N3.frac (-25142923595) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((112296029877 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (249734983349 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P07LogDown + (1 : Rat)) = N3.frac (249734983349) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25142923595 : Int) * 137438953472 * (249734983349 : Int) = (-25142923595 : Int) * 137438953472 * (249734983349 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P07LogDown - (1 : Rat)) / (q11EdgeS002G021082P07LogDown + (1 : Rat))) = N3.frac (-25142923595) (249734983349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P07LogDown = ((q11EdgeS002G021082P07LogDown - (1 : Rat)) / (q11EdgeS002G021082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P07LogDown = N3.frac (-25142923595) (249734983349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt23 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25142923595 : Int) * 249734983349 = (-25142923595 : Int) * 249734983349 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P07LogDown = q11EdgeS002G021082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P07LogH0 : Rat := ((656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468 : Rat) / 653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693)
def q11EdgeS002G021082P07LogH1 : Rat := ((3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671 : Rat) / 10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293)
def q11EdgeS002G021082P07LogH2 : Rat := ((169343042383896635607887781361633089699909854411871212820544699312348768 : Rat) / 840580942203272262449940751642431916978326246794078843697443038691844465)
def q11EdgeS002G021082P07LogH3 : Rat := ((388142597170899466515491607512379411160586212799 : Rat) / 2695570955423431360017217913638633894632969059493)
def q11EdgeS002G021082P07LogH4 : Rat := ((691732680453714449330036 : Rat) / 6174388628924205418324299)
def q11EdgeS002G021082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P07LogP1 : Rat := ((632166606904007724025 : Rat) / 62367561908325307255801)
def q11EdgeS002G021082P07LogP2 : Rat := ((399634618884526226206567783396860562200625 : Rat) / 3889712778388789841294686744067292777248151601)
def q11EdgeS002G021082P07LogP3 : Rat := ((252635661021607232598393048582358144037106097494018951682515625 : Rat) / 242591902511766886709939610863616714856659811484582638873720934687401)
def q11EdgeS002G021082P07LogP4 : Rat := ((159707828610980525824473255265054546113715338273106474327831720758946144542750390625 : Rat) / 15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201)
def q11EdgeS002G021082P07LogP5 : Rat := ((100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625 : Rat) / 943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001)
def q11EdgeS002G021082P07LogP6 : Rat := ((63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625 : Rat) / 58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801)
theorem q11EdgeS002G021082P07LogH6_exact : hsum (q11EdgeS002G021082P07LogY ^ 2) 6 0 = q11EdgeS002G021082P07LogH6 := by
  have hBridge1 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt2 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge6 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge8 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P07LogH5_exact : hsum (q11EdgeS002G021082P07LogY ^ 2) 5 1 = q11EdgeS002G021082P07LogH5 := by
  have hBridge1 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt2 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge6 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge8 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (632166606904007724025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62367561908325307255801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH6)) = q11EdgeS002G021082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 5 0 q11EdgeS002G021082P07LogH6 q11EdgeS002G021082P07LogH5 q11EdgeS002G021082P07LogH6_exact hBridge32
theorem q11EdgeS002G021082P07LogH4_exact : hsum (q11EdgeS002G021082P07LogY ^ 2) 4 2 = q11EdgeS002G021082P07LogH4 := by
  have hBridge1 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt2 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge6 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge8 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogH4 = N3.frac (691732680453714449330036) (6174388628924205418324299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (686043180991578379813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (632166606904007724025 : Int) * (1 : Int) * (686043180991578379813811 : Int) = (632166606904007724025 : Int) * 62367561908325307255801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH5) = N3.frac (632166606904007724025) (686043180991578379813811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (686043180991578379813811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6174388628924205418324299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 686043180991578379813811 + (632166606904007724025 : Int) * 9) * (6174388628924205418324299 : Int) = (691732680453714449330036 : Int) * 9 * 686043180991578379813811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH5)) = N3.frac (691732680453714449330036) (6174388628924205418324299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6174388628924205418324299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6174388628924205418324299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (691732680453714449330036 : Int) * 6174388628924205418324299 = (691732680453714449330036 : Int) * 6174388628924205418324299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH5)) = q11EdgeS002G021082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 4 1 q11EdgeS002G021082P07LogH5 q11EdgeS002G021082P07LogH4 q11EdgeS002G021082P07LogH5_exact hBridge32
theorem q11EdgeS002G021082P07LogH3_exact : hsum (q11EdgeS002G021082P07LogY ^ 2) 3 3 = q11EdgeS002G021082P07LogH3 := by
  have hBridge1 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt2 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge6 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge8 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogH3 = N3.frac (388142597170899466515491607512379411160586212799) (2695570955423431360017217913638633894632969059493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P07LogH4 = N3.frac (691732680453714449330036) (6174388628924205418324299) := rfl
  have hInt19 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6174388628924205418324299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385081565060490194288173987662661984947567008499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (632166606904007724025 : Int) * (691732680453714449330036 : Int) * (385081565060490194288173987662661984947567008499 : Int) = (437290301487038889616802835673918030431314900 : Int) * 62367561908325307255801 * 6174388628924205418324299 := rfl
  have hBridge23 : ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH4) = N3.frac (437290301487038889616802835673918030431314900) (385081565060490194288173987662661984947567008499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385081565060490194288173987662661984947567008499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2695570955423431360017217913638633894632969059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 385081565060490194288173987662661984947567008499 + (437290301487038889616802835673918030431314900 : Int) * 7) * (2695570955423431360017217913638633894632969059493 : Int) = (388142597170899466515491607512379411160586212799 : Int) * 7 * 385081565060490194288173987662661984947567008499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH4)) = N3.frac (388142597170899466515491607512379411160586212799) (2695570955423431360017217913638633894632969059493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2695570955423431360017217913638633894632969059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2695570955423431360017217913638633894632969059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (388142597170899466515491607512379411160586212799 : Int) * 2695570955423431360017217913638633894632969059493 = (388142597170899466515491607512379411160586212799 : Int) * 2695570955423431360017217913638633894632969059493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH4)) = q11EdgeS002G021082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 3 2 q11EdgeS002G021082P07LogH4 q11EdgeS002G021082P07LogH3 q11EdgeS002G021082P07LogH4_exact hBridge32
theorem q11EdgeS002G021082P07LogH2_exact : hsum (q11EdgeS002G021082P07LogY ^ 2) 2 4 = q11EdgeS002G021082P07LogH2 := by
  have hBridge1 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt2 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge6 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge8 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogH2 = N3.frac (169343042383896635607887781361633089699909854411871212820544699312348768) (840580942203272262449940751642431916978326246794078843697443038691844465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P07LogH3 = N3.frac (388142597170899466515491607512379411160586212799) (2695570955423431360017217913638633894632969059493) := rfl
  have hInt19 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2695570955423431360017217913638633894632969059493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168116188440654452489988150328486383395665249358815768739488607738368893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (632166606904007724025 : Int) * (388142597170899466515491607512379411160586212799 : Int) * (168116188440654452489988150328486383395665249358815768739488607738368893 : Int) = (245370788648436623579926206629341260848921010611088816211218314795975 : Int) * 62367561908325307255801 * 2695570955423431360017217913638633894632969059493 := rfl
  have hBridge23 : ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH3) = N3.frac (245370788648436623579926206629341260848921010611088816211218314795975) (168116188440654452489988150328486383395665249358815768739488607738368893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168116188440654452489988150328486383395665249358815768739488607738368893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (840580942203272262449940751642431916978326246794078843697443038691844465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168116188440654452489988150328486383395665249358815768739488607738368893 + (245370788648436623579926206629341260848921010611088816211218314795975 : Int) * 5) * (840580942203272262449940751642431916978326246794078843697443038691844465 : Int) = (169343042383896635607887781361633089699909854411871212820544699312348768 : Int) * 5 * 168116188440654452489988150328486383395665249358815768739488607738368893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH3)) = N3.frac (169343042383896635607887781361633089699909854411871212820544699312348768) (840580942203272262449940751642431916978326246794078843697443038691844465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (840580942203272262449940751642431916978326246794078843697443038691844465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (840580942203272262449940751642431916978326246794078843697443038691844465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169343042383896635607887781361633089699909854411871212820544699312348768 : Int) * 840580942203272262449940751642431916978326246794078843697443038691844465 = (169343042383896635607887781361633089699909854411871212820544699312348768 : Int) * 840580942203272262449940751642431916978326246794078843697443038691844465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH3)) = q11EdgeS002G021082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 2 3 q11EdgeS002G021082P07LogH3 q11EdgeS002G021082P07LogH2 q11EdgeS002G021082P07LogH3_exact hBridge32
theorem q11EdgeS002G021082P07LogH1_exact : hsum (q11EdgeS002G021082P07LogY ^ 2) 1 5 = q11EdgeS002G021082P07LogH1 := by
  have hBridge1 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt2 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge6 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge8 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogH1 = N3.frac (3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671) (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P07LogH2 = N3.frac (169343042383896635607887781361633089699909854411871212820544699312348768) (840580942203272262449940751642431916978326246794078843697443038691844465) := rfl
  have hInt19 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (840580942203272262449940751642431916978326246794078843697443038691844465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (632166606904007724025 : Int) * (169343042383896635607887781361633089699909854411871212820544699312348768 : Int) * (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) = (21410603301325900702398534687799010899844463209250185690482445935779013788195160067338550240 : Int) * 62367561908325307255801 * 840580942203272262449940751642431916978326246794078843697443038691844465 := rfl
  have hBridge23 : ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH2) = N3.frac (21410603301325900702398534687799010899844463209250185690482445935779013788195160067338550240) (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 + (21410603301325900702398534687799010899844463209250185690482445935779013788195160067338550240 : Int) * 3) * (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) = (3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671 : Int) * 3 * 10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH2)) = N3.frac (3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671) (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671 : Int) * 10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 = (3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671 : Int) * 10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH2)) = q11EdgeS002G021082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 1 4 q11EdgeS002G021082P07LogH2 q11EdgeS002G021082P07LogH1 q11EdgeS002G021082P07LogH2_exact hBridge32
theorem q11EdgeS002G021082P07LogH0_exact : hsum (q11EdgeS002G021082P07LogY ^ 2) 0 6 = q11EdgeS002G021082P07LogH0 := by
  have hBridge1 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt2 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge6 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge8 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P07LogH0 = N3.frac (656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468) (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P07LogH1 = N3.frac (3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671) (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293) := rfl
  have hInt19 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (632166606904007724025 : Int) * (3516409533422725889243243139048564087224692283319463117921949645902185374110328080586555949671 : Int) * (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) = (2222956683228749567720523522991345287935310704576801062823505005770438222916855640074018411309722117701403157545775 : Int) * 62367561908325307255801 * 10484996790364199965622533813082295228974543460330638796694401599899219080966398761557652198293 := rfl
  have hBridge23 : ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH1) = N3.frac (2222956683228749567720523522991345287935310704576801062823505005770438222916855640074018411309722117701403157545775) (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 + (2222956683228749567720523522991345287935310704576801062823505005770438222916855640074018411309722117701403157545775 : Int) * 1) * (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) = (656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468 : Int) * 1 * 653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH1)) = N3.frac (656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468) (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468 : Int) * 653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 = (656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468 : Int) * 653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P07LogY ^ 2) * q11EdgeS002G021082P07LogH1)) = q11EdgeS002G021082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 0 5 q11EdgeS002G021082P07LogH1 q11EdgeS002G021082P07LogH0 q11EdgeS002G021082P07LogH1_exact hBridge32
theorem q11EdgeS002G021082P07LogP0_exact : (q11EdgeS002G021082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P07LogP0 := by
  have hBridge1 : q11EdgeS002G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P07LogP1_exact : (q11EdgeS002G021082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P07LogP1 := by
  have hBridge1 : q11EdgeS002G021082P07LogP1 = N3.frac (632166606904007724025) (62367561908325307255801) := rfl
  have hBridge2 : q11EdgeS002G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt4 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge8 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge10 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (632166606904007724025 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 1 * 62367561908325307255801 := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogP0 * (q11EdgeS002G021082P07LogY ^ 2)) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (632166606904007724025 : Int) * 62367561908325307255801 = (632166606904007724025 : Int) * 62367561908325307255801 := rfl
  have hBridge19 : (q11EdgeS002G021082P07LogP0 * (q11EdgeS002G021082P07LogY ^ 2)) = q11EdgeS002G021082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 0 q11EdgeS002G021082P07LogP0 q11EdgeS002G021082P07LogP1 q11EdgeS002G021082P07LogP0_exact hBridge19
theorem q11EdgeS002G021082P07LogP2_exact : (q11EdgeS002G021082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P07LogP2 := by
  have hBridge1 : q11EdgeS002G021082P07LogP2 = N3.frac (399634618884526226206567783396860562200625) (3889712778388789841294686744067292777248151601) := rfl
  have hBridge2 : q11EdgeS002G021082P07LogP1 = N3.frac (632166606904007724025) (62367561908325307255801) := rfl
  have hBridge3 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt4 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge8 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge10 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge9.trans hBridge8
  have hInt11 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3889712778388789841294686744067292777248151601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (632166606904007724025 : Int) * (632166606904007724025 : Int) * (3889712778388789841294686744067292777248151601 : Int) = (399634618884526226206567783396860562200625 : Int) * 62367561908325307255801 * 62367561908325307255801 := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogP1 * (q11EdgeS002G021082P07LogY ^ 2)) = N3.frac (399634618884526226206567783396860562200625) (3889712778388789841294686744067292777248151601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3889712778388789841294686744067292777248151601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3889712778388789841294686744067292777248151601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399634618884526226206567783396860562200625 : Int) * 3889712778388789841294686744067292777248151601 = (399634618884526226206567783396860562200625 : Int) * 3889712778388789841294686744067292777248151601 := rfl
  have hBridge19 : (q11EdgeS002G021082P07LogP1 * (q11EdgeS002G021082P07LogY ^ 2)) = q11EdgeS002G021082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 1 q11EdgeS002G021082P07LogP1 q11EdgeS002G021082P07LogP2 q11EdgeS002G021082P07LogP1_exact hBridge19
theorem q11EdgeS002G021082P07LogP3_exact : (q11EdgeS002G021082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P07LogP3 := by
  have hBridge1 : q11EdgeS002G021082P07LogP3 = N3.frac (252635661021607232598393048582358144037106097494018951682515625) (242591902511766886709939610863616714856659811484582638873720934687401) := rfl
  have hBridge2 : q11EdgeS002G021082P07LogP2 = N3.frac (399634618884526226206567783396860562200625) (3889712778388789841294686744067292777248151601) := rfl
  have hBridge3 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt4 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge8 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge10 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge9.trans hBridge8
  have hInt11 : (3889712778388789841294686744067292777248151601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242591902511766886709939610863616714856659811484582638873720934687401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399634618884526226206567783396860562200625 : Int) * (632166606904007724025 : Int) * (242591902511766886709939610863616714856659811484582638873720934687401 : Int) = (252635661021607232598393048582358144037106097494018951682515625 : Int) * 3889712778388789841294686744067292777248151601 * 62367561908325307255801 := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogP2 * (q11EdgeS002G021082P07LogY ^ 2)) = N3.frac (252635661021607232598393048582358144037106097494018951682515625) (242591902511766886709939610863616714856659811484582638873720934687401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242591902511766886709939610863616714856659811484582638873720934687401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242591902511766886709939610863616714856659811484582638873720934687401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252635661021607232598393048582358144037106097494018951682515625 : Int) * 242591902511766886709939610863616714856659811484582638873720934687401 = (252635661021607232598393048582358144037106097494018951682515625 : Int) * 242591902511766886709939610863616714856659811484582638873720934687401 := rfl
  have hBridge19 : (q11EdgeS002G021082P07LogP2 * (q11EdgeS002G021082P07LogY ^ 2)) = q11EdgeS002G021082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 2 q11EdgeS002G021082P07LogP2 q11EdgeS002G021082P07LogP3 q11EdgeS002G021082P07LogP2_exact hBridge19
theorem q11EdgeS002G021082P07LogP4_exact : (q11EdgeS002G021082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P07LogP4 := by
  have hBridge1 : q11EdgeS002G021082P07LogP4 = N3.frac (159707828610980525824473255265054546113715338273106474327831720758946144542750390625) (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201) := rfl
  have hBridge2 : q11EdgeS002G021082P07LogP3 = N3.frac (252635661021607232598393048582358144037106097494018951682515625) (242591902511766886709939610863616714856659811484582638873720934687401) := rfl
  have hBridge3 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt4 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge8 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge10 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge9.trans hBridge8
  have hInt11 : (242591902511766886709939610863616714856659811484582638873720934687401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (252635661021607232598393048582358144037106097494018951682515625 : Int) * (632166606904007724025 : Int) * (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 : Int) = (159707828610980525824473255265054546113715338273106474327831720758946144542750390625 : Int) * 242591902511766886709939610863616714856659811484582638873720934687401 * 62367561908325307255801 := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogP3 * (q11EdgeS002G021082P07LogY ^ 2)) = N3.frac (159707828610980525824473255265054546113715338273106474327831720758946144542750390625) (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159707828610980525824473255265054546113715338273106474327831720758946144542750390625 : Int) * 15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 = (159707828610980525824473255265054546113715338273106474327831720758946144542750390625 : Int) * 15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 := rfl
  have hBridge19 : (q11EdgeS002G021082P07LogP3 * (q11EdgeS002G021082P07LogY ^ 2)) = q11EdgeS002G021082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 3 q11EdgeS002G021082P07LogP3 q11EdgeS002G021082P07LogP4 q11EdgeS002G021082P07LogP3_exact hBridge19
theorem q11EdgeS002G021082P07LogP5_exact : (q11EdgeS002G021082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P07LogP5 := by
  have hBridge1 : q11EdgeS002G021082P07LogP5 = N3.frac (100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625) (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001) := rfl
  have hBridge2 : q11EdgeS002G021082P07LogP4 = N3.frac (159707828610980525824473255265054546113715338273106474327831720758946144542750390625) (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201) := rfl
  have hBridge3 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt4 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge8 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge10 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge9.trans hBridge8
  have hInt11 : (15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159707828610980525824473255265054546113715338273106474327831720758946144542750390625 : Int) * (632166606904007724025 : Int) * (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 : Int) = (100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625 : Int) * 15129865498361038911432227724505476520886787100044211827841849350503923637758151171078863201 * 62367561908325307255801 := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogP4 * (q11EdgeS002G021082P07LogY ^ 2)) = N3.frac (100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625) (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625 : Int) * 943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 = (100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625 : Int) * 943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 := rfl
  have hBridge19 : (q11EdgeS002G021082P07LogP4 * (q11EdgeS002G021082P07LogY ^ 2)) = q11EdgeS002G021082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 4 q11EdgeS002G021082P07LogP4 q11EdgeS002G021082P07LogP5 q11EdgeS002G021082P07LogP4_exact hBridge19
theorem q11EdgeS002G021082P07LogP6_exact : (q11EdgeS002G021082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P07LogP6 := by
  have hBridge1 : q11EdgeS002G021082P07LogP6 = N3.frac (63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625) (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801) := rfl
  have hBridge2 : q11EdgeS002G021082P07LogP5 = N3.frac (100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625) (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001) := rfl
  have hBridge3 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hInt4 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge8 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge10 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge9.trans hBridge8
  have hInt11 : (943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100961956109010363994139891792860966958222723795990832741455467974917973928870186132220923692585947265625 : Int) * (632166606904007724025 : Int) * (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 : Int) = (63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625 : Int) * 943612823133667221869856450385862673889098136728028688280507486796252226735223345088966061183813526972471992679001 * 62367561908325307255801 := rfl
  have hBridge15 : (q11EdgeS002G021082P07LogP5 * (q11EdgeS002G021082P07LogY ^ 2)) = N3.frac (63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625) (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625 : Int) * 58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 = (63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625 : Int) * 58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 := rfl
  have hBridge19 : (q11EdgeS002G021082P07LogP5 * (q11EdgeS002G021082P07LogY ^ 2)) = q11EdgeS002G021082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07LogY ^ 2) 5 q11EdgeS002G021082P07LogP5 q11EdgeS002G021082P07LogP6 q11EdgeS002G021082P07LogP5_exact hBridge19
def q11EdgeS002G021082P07LogPositive : QI := ⟨((539976587129 : Rat) / 1099511627776), ((134994146783 : Rat) / 274877906944)⟩
theorem q11EdgeS002G021082P07LogPositive_exact : logPos q11EdgeS002G021082P07LogArgument q11EdgeS002G021082P07LogK = q11EdgeS002G021082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P07LogArgument q11EdgeS002G021082P07LogK q11EdgeS002G021082P07LogDown q11EdgeS002G021082P07LogUp q11EdgeS002G021082P07LogY q11EdgeS002G021082P07LogH0 q11EdgeS002G021082P07LogP6 q11EdgeS002G021082P07LogPositive
    q11EdgeS002G021082P07LogDown_exact q11EdgeS002G021082P07LogUp_exact q11EdgeS002G021082P07LogY_exact q11EdgeS002G021082P07LogH0_exact q11EdgeS002G021082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P07LogDown = N3.frac (112296029877) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G021082P07LogUp = N3.frac (898368239017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P07LogY = N3.frac (-25142923595) (249734983349) := rfl
  have hBridge7 : q11EdgeS002G021082P07LogH0 = N3.frac (656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468) (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693) := rfl
  have hBridge8 : q11EdgeS002G021082P07LogP6 = N3.frac (63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625) (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (112296029877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112296029876 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (249734983349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249734983348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25142923595 : Int) * 1 < (0 : Int) * 249734983349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25142923594 rfl
  have hBridge16 : q11EdgeS002G021082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082P07LogY) = N3.frac (25142923595) (249734983349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25142923595) (249734983349))
  have hInt18 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25142923595 : Int) * (656146643114860134323531043640394178293080319457100682041215193355573231350426633786727498811692496309624494084093468 : Int) * (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 : Int) = (-16497444914952661166407978040861041480505725989308074328784662247492329423271035523952735027707837727347708117896891570762577460 : Int) * 249734983349 * 653923686431631384755810520117402833005145008752523880978391688349802793127509778146653480400382774191923090926547693 := rfl
  have hBridge22 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0) = N3.frac (-16497444914952661166407978040861041480505725989308074328784662247492329423271035523952735027707837727347708117896891570762577460) (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16497444914952661166407978040861041480505725989308074328784662247492329423271035523952735027707837727347708117896891570762577460 : Int) * (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 : Int) = (-32994889829905322332815956081722082961011451978616148657569324494984658846542071047905470055415675454695416235793783141525154920 : Int) * 1 * 163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) = N3.frac (-32994889829905322332815956081722082961011451978616148657569324494984658846542071047905470055415675454695416235793783141525154920) (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14697111340885928731448578640915353606853487713470118641774951518808755918649848140389653586744587800859845602660370703113779104761898973707702428549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25142923595 : Int) * (63824777219824435980218423233379384528981822577350612939129459816213197576907224379296592777994200592022957673046328369140625 : Int) * (14697111340885928731448578640915353606853487713470118641774951518808755918649848140389653586744587800859845602660370703113779104761898973707702428549 : Int) = (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875 : Int) * 249734983349 * 58850831164278609117070891341873447215601566862681676466204362054087686873141218752133609740410129090551605059103235598701643977588134801 := rfl
  have hBridge32 : ((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) = N3.frac (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875) (14697111340885928731448578640915353606853487713470118641774951518808755918649848140389653586744587800859845602660370703113779104761898973707702428549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (249734983349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25142923595 : Int) * (-25142923595 : Int) * (62367561908325307255801 : Int) = (632166606904007724025 : Int) * 249734983349 * 249734983349 := rfl
  have hBridge37 : (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) = N3.frac (632166606904007724025) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082P07LogY ^ 2) = (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogY) := pow_two q11EdgeS002G021082P07LogY
  have hBridge39 : (q11EdgeS002G021082P07LogY ^ 2) = N3.frac (632166606904007724025) (62367561908325307255801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 62367561908325307255801 - (632166606904007724025 : Int) * 1) * (62367561908325307255801 : Int) = (61735395301421299531776 : Int) * 1 * 62367561908325307255801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2)) = N3.frac (61735395301421299531776) (62367561908325307255801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14697111340885928731448578640915353606853487713470118641774951518808755918649848140389653586744587800859845602660370703113779104761898973707702428549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62367561908325307255801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14548139299597618714056589100226540921111512754980337380781758798084529821438339680445983344621105833544772247021160475385067911650008613260386893824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61735395301421299531776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875 : Int) * 62367561908325307255801 * (14548139299597618714056589100226540921111512754980337380781758798084529821438339680445983344621105833544772247021160475385067911650008613260386893824 : Int) = (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875 : Int) * 14697111340885928731448578640915353606853487713470118641774951518808755918649848140389653586744587800859845602660370703113779104761898973707702428549 * (61735395301421299531776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))) = N3.frac (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875) (14548139299597618714056589100226540921111512754980337380781758798084529821438339680445983344621105833544772247021160475385067911650008613260386893824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14548139299597618714056589100226540921111512754980337380781758798084529821438339680445983344621105833544772247021160475385067911650008613260386893824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875 : Int) * (7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 : Int) = (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875 : Int) * 1 * 14548139299597618714056589100226540921111512754980337380781758798084529821438339680445983344621105833544772247021160475385067911650008613260386893824 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2)))) = N3.frac (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875) (7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G021082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G021082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G021082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((898368239017 : Int) * 137438953472 - (112296029877 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G021082P07LogUp - q11EdgeS002G021082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898368239016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (112296029877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (898368239016 : Int) = (1 : Int) * 1099511627776 * (112296029877 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082P07LogUp - q11EdgeS002G021082P07LogDown) / q11EdgeS002G021082P07LogDown) = N3.frac (1) (898368239016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32994889829905322332815956081722082961011451978616148657569324494984658846542071047905470055415675454695416235793783141525154920 : Int) * 7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 - (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875 : Int) * 163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857) * (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 : Int) = (-113164031476570812720641399211813317077277256644856693629348965594625679690885845541229312319240468641935372742766139866169102094791275001384390594815 : Int) * 163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 * 7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) = N3.frac (-113164031476570812720641399211813317077277256644856693629348965594625679690885845541229312319240468641935372742766139866169102094791275001384390594815) (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-113164031476570812720641399211813317077277256644856693629348965594625679690885845541229312319240468641935372742766139866169102094791275001384390594815 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224) * (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 : Int) = (131163614002677022568805389175820423240284112185006728974321845728321666524275625299833311284045360702678681263214812885411011601155110992153668174996803581094423029 : Int) * 560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) + ((q11EdgeS002G021082P07LogK : Rat) * L2.lo)) = N3.frac (131163614002677022568805389175820423240284112185006728974321845728321666524275625299833311284045360702678681263214812885411011601155110992153668174996803581094423029) (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (186701121011502773497059560119573941820931080355580996386699237908751466041792025899056786255970858197157910503438226100775038199508443870174965137408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32994889829905322332815956081722082961011451978616148657569324494984658846542071047905470055415675454695416235793783141525154920 : Int) * 7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 + (1604741497105942313164600746768230718860315028206172438654950393972671168906817478972175532060936982838336991259322825080583690185546875 : Int) * 163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857) * (186701121011502773497059560119573941820931080355580996386699237908751466041792025899056786255970858197157910503438226100775038199508443870174965137408 : Int) = (-37721343825441227510029028031861989520758316371384068371668405013024272443404684727072554142492917869999329482469678656505055459909621704365272125355 : Int) * 163307620942520161098898152672518626025665316392142010677863506118837997829132346079289191007862489966046340042830001093409363857 * 7274069649798809357028294550113270460555756377490168690390879399042264910719169840222991672310552916772386123510580237692533955825004306630193446912 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) = N3.frac (-37721343825441227510029028031861989520758316371384068371668405013024272443404684727072554142492917869999329482469678656505055459909621704365272125355) (186701121011502773497059560119573941820931080355580996386699237908751466041792025899056786255970858197157910503438226100775038199508443870174965137408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (186701121011502773497059560119573941820931080355580996386699237908751466041792025899056786255970858197157910503438226100775038199508443870174965137408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898368239016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37721343825441227510029028031861989520758316371384068371668405013024272443404684727072554142492917869999329482469678656505055459909621704365272125355 : Int) * 898368239016 + (1 : Int) * 186701121011502773497059560119573941820931080355580996386699237908751466041792025899056786255970858197157910503438226100775038199508443870174965137408) * (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 : Int) = (-113164031475700215071299805173150040573507586894835683345631221574851389285829782989930335829730930589282373626725216253155655185076565149623834668801 : Int) * 186701121011502773497059560119573941820931080355580996386699237908751466041792025899056786255970858197157910503438226100775038199508443870174965137408 * 898368239016 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) + ((q11EdgeS002G021082P07LogUp - q11EdgeS002G021082P07LogDown) / q11EdgeS002G021082P07LogDown)) = N3.frac (-113164031475700215071299805173150040573507586894835683345631221574851389285829782989930335829730930589282373626725216253155655185076565149623834668801) (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-113164031475700215071299805173150040573507586894835683345631221574851389285829782989930335829730930589282373626725216253155655185076565149623834668801 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224) * (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 : Int) = (131163614003092155878122833691858261615500047143645746131485721909371506208865087706480626732632260522219739553128389100966641637139638832797971039363585450797012491 : Int) * 560103363034508320491178680358721825462793241066742989160097713726254398125376077697170358767912574591473731510314678302325114598525331610524895412224 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) + ((q11EdgeS002G021082P07LogUp - q11EdgeS002G021082P07LogDown) / q11EdgeS002G021082P07LogDown)) + ((q11EdgeS002G021082P07LogK : Rat) * L2.hi)) = N3.frac (131163614003092155878122833691858261615500047143645746131485721909371506208865087706480626732632260522219739553128389100966641637139638832797971039363585450797012491) (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539976587129 : Int) * 267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 ≤ (131163614002677022568805389175820423240284112185006728974321845728321666524275625299833311284045360702678681263214812885411011601155110992153668174996803581094423029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203652790388736188069540757096019295458789619715598060457354797212154745571302456489295969648926485323850103297119968542999095888642772174711881046075084171330453504 rfl
  have hInt115 : (131163614002677022568805389175820423240284112185006728974321845728321666524275625299833311284045360702678681263214812885411011601155110992153668174996803581094423029 : Int) * 1099511627776 < ((539976587129 : Int)+1) * 267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63425305540652011017210551516194709755326114893406431901853173276514839716447824700226944650043057461543483581806632057398545578702146844283830953924915828669546495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) + ((q11EdgeS002G021082P07LogK : Rat) * L2.lo))) = N3.frac (539976587129) 1099511627776 := root129_rdn_cert (539976587129 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539976587132 : Int)-1) * 267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 < (131163614003092155878122833691858261615500047143645746131485721909371506208865087706480626732632260522219739553128389100966641637139638832797971039363585450797012491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125940499201620917237366349813662986897487138555634595150762572421617808025350145726584000624017053361638036666275400488789473771560709157380138105493960537214550015 rfl
  have hInt119 : (131163614003092155878122833691858261615500047143645746131485721909371506208865087706480626732632260522219739553128389100966641637139638832797971039363585450797012491 : Int) * 1099511627776 ≤ (539976587132 : Int) * 267078095929388199086751308612214005214115734609004492359207970488669585287750281189522914298969542785393586878926600600397641467344919018995712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141137596727767281849384958798551018316628596053369897208445398067051777262400135462938913674952489423755550212651200111608167695784209861615573894506039462785449984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) + ((q11EdgeS002G021082P07LogUp - q11EdgeS002G021082P07LogDown) / q11EdgeS002G021082P07LogDown)) + ((q11EdgeS002G021082P07LogK : Rat) * L2.hi))) = N3.frac (539976587132) 1099511627776 := root129_rup_cert (539976587132 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082P07LogPositive.lo = N3.frac (539976587129) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G021082P07LogPositive.hi = N3.frac (134994146783) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539976587129 : Int) * 1099511627776 = (539976587129 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) + ((q11EdgeS002G021082P07LogK : Rat) * L2.lo))) = q11EdgeS002G021082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539976587132 : Int) * 274877906944 = (134994146783 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082P07LogY * q11EdgeS002G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P07LogY) * q11EdgeS002G021082P07LogP6) / ((1 : Rat) - (q11EdgeS002G021082P07LogY ^ 2))))) + ((q11EdgeS002G021082P07LogUp - q11EdgeS002G021082P07LogDown) / q11EdgeS002G021082P07LogDown)) + ((q11EdgeS002G021082P07LogK : Rat) * L2.hi))) = q11EdgeS002G021082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082P07LogValue : QI := ⟨((539976587129 : Rat) / 1099511627776), ((134994146783 : Rat) / 274877906944)⟩
theorem q11EdgeS002G021082P07LogValue_exact : logI q11EdgeS002G021082P07LogArgument = q11EdgeS002G021082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P07LogArgument q11EdgeS002G021082P07LogK q11EdgeS002G021082P07LogPositive q11EdgeS002G021082P07LogValue q11EdgeS002G021082P07LogK_exact q11EdgeS002G021082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P07LogArgument = N3.frac (646121279771781076407573477651188239355369) (395393464065756986675544895183605562890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395393464065756986675544895183605562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395393464065756986675544895183605562890624 rfl
  have hInt7 : (0 : Int) * 395393464065756986675544895183605562890625 < (646121279771781076407573477651188239355369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646121279771781076407573477651188239355368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P07LogPositive.lo = N3.frac (539976587129) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G021082P07LogPositive.hi = N3.frac (134994146783) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G021082P07LogValue.lo = N3.frac (539976587129) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G021082P07LogValue.hi = N3.frac (134994146783) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (539976587129 : Int) * 1099511627776 = (539976587129 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G021082P07LogPositive.lo = q11EdgeS002G021082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134994146783 : Int) * 274877906944 = (134994146783 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G021082P07LogPositive.hi = q11EdgeS002G021082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P07AtanMagnitude : Rat := ((796025159628183064787 : Rat) / 111647772081250000000)
def q11EdgeS002G021082P07AtanReduced : Rat := ((111647772081250000000 : Rat) / 796025159628183064787)
def q11EdgeS002G021082P07AtanRatio : Rat := ((-349434071303183064787 : Rat) / 3295748410593982259148)
def q11EdgeS002G021082P07AtanDown : Rat := ((-29144125755 : Rat) / 274877906944)
def q11EdgeS002G021082P07AtanUp : Rat := ((-116576503019 : Rat) / 1099511627776)
def q11EdgeS002G021082P07AtanIndex : Nat := 1
theorem q11EdgeS002G021082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P07AtanArgument = q11EdgeS002G021082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P07AtanArgument = N3.frac (796025159628183064787) (111647772081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (111647772081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111647772081249999999 rfl
  have hInt5 : (0 : Int) * 111647772081250000000 ≤ (796025159628183064787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796025159628183064787 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P07AtanMagnitude = N3.frac (796025159628183064787) (111647772081250000000) := rfl
  have hInt8 : (111647772081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111647772081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (796025159628183064787 : Int) * 111647772081250000000 = (796025159628183064787 : Int) * 111647772081250000000 := rfl
  have hBridge11 : q11EdgeS002G021082P07AtanArgument = q11EdgeS002G021082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P07AtanMagnitude = q11EdgeS002G021082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P07AtanMagnitude = N3.frac (796025159628183064787) (111647772081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (111647772081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111647772081249999999 rfl
  have hInt5 : (1 : Int) * 111647772081250000000 < (796025159628183064787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684377387546933064786 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (111647772081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 111647772081250000000 * (796025159628183064787 : Int) = (111647772081250000000 : Int) * 1 * (796025159628183064787 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P07AtanMagnitude) = N3.frac (111647772081250000000) (796025159628183064787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P07AtanReduced = N3.frac (111647772081250000000) (796025159628183064787) := rfl
  have hInt14 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (111647772081250000000 : Int) * 796025159628183064787 = (111647772081250000000 : Int) * 796025159628183064787 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P07AtanMagnitude) = q11EdgeS002G021082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P07AtanIndex_exact : atIdx q11EdgeS002G021082P07AtanReduced = q11EdgeS002G021082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P07AtanReduced = N3.frac (111647772081250000000) (796025159628183064787) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (796025159628183064787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796025159628183064786 rfl
  have hInt12 : (1 : Int) * 796025159628183064787 ≤ (111647772081250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97157017021816935213 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G021082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (796025159628183064787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796025159628183064786 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (111647772081250000000 : Int) * 8 < (3 : Int) * 796025159628183064787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1494893302234549194360 rfl
  have hBridge25 : q11EdgeS002G021082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G021082P07AtanIndex]
theorem q11EdgeS002G021082P07AtanRatio_exact : (q11EdgeS002G021082P07AtanReduced - (q11EdgeS002G021082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P07AtanReduced * ((q11EdgeS002G021082P07AtanIndex : Rat) / 4)) = q11EdgeS002G021082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P07AtanReduced = N3.frac (111647772081250000000) (796025159628183064787) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G021082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G021082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G021082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3184100638512732259148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((111647772081250000000 : Int) * 4 - (1 : Int) * 796025159628183064787) * (3184100638512732259148 : Int) = (-349434071303183064787 : Int) * 796025159628183064787 * 4 := rfl
  have hBridge16 : (q11EdgeS002G021082P07AtanReduced - ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-349434071303183064787) (3184100638512732259148) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111647772081250000000 : Int) * (1 : Int) * (796025159628183064787 : Int) = (27911943020312500000 : Int) * 796025159628183064787 * 4 := rfl
  have hBridge22 : (q11EdgeS002G021082P07AtanReduced * ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (27911943020312500000) (796025159628183064787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 796025159628183064787 + (27911943020312500000 : Int) * 1) * (796025159628183064787 : Int) = (823937102648495564787 : Int) * 1 * 796025159628183064787 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P07AtanReduced * ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (823937102648495564787) (796025159628183064787) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3184100638512732259148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (796025159628183064787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3295748410593982259148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (823937102648495564787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-349434071303183064787 : Int) * 796025159628183064787 * (3295748410593982259148 : Int) = (-349434071303183064787 : Int) * 3184100638512732259148 * (823937102648495564787 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P07AtanReduced - ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P07AtanReduced * ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-349434071303183064787) (3295748410593982259148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P07AtanRatio = N3.frac (-349434071303183064787) (3295748410593982259148) := rfl
  have hInt35 : (3295748410593982259148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3295748410593982259148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-349434071303183064787 : Int) * 3295748410593982259148 = (-349434071303183064787 : Int) * 3295748410593982259148 := rfl
  have hBridge38 : ((q11EdgeS002G021082P07AtanReduced - ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P07AtanReduced * ((q11EdgeS002G021082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P07AtanDown_exact : rdn q11EdgeS002G021082P07AtanRatio = q11EdgeS002G021082P07AtanDown := by
  have hBridge1 : q11EdgeS002G021082P07AtanRatio = N3.frac (-349434071303183064787) (3295748410593982259148) := rfl
  have hInt2 : 0 < (3295748410593982259148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-116576503020 : Int) * 3295748410593982259148 ≤ (-349434071303183064787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1811911653322407903248 rfl
  have hInt4 : (-349434071303183064787 : Int) * 1099511627776 < ((-116576503020 : Int)+1) * 3295748410593982259148 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1483836757271574355899 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P07AtanRatio) = N3.frac (-116576503020) 1099511627776 := root129_rdn_cert (-116576503020 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116576503020 : Int) * 274877906944 = (-29144125755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P07AtanRatio) = q11EdgeS002G021082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P07AtanUp_exact : rup q11EdgeS002G021082P07AtanRatio = q11EdgeS002G021082P07AtanUp := by
  have hBridge1 : q11EdgeS002G021082P07AtanRatio = N3.frac (-349434071303183064787) (3295748410593982259148) := rfl
  have hInt2 : 0 < (3295748410593982259148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-116576503019 : Int)-1) * 3295748410593982259148 < (-349434071303183064787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1811911653322407903247 rfl
  have hInt4 : (-349434071303183064787 : Int) * 1099511627776 ≤ (-116576503019 : Int) * 3295748410593982259148 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1483836757271574355900 rfl
  have hBridge5 : (rup q11EdgeS002G021082P07AtanRatio) = N3.frac (-116576503019) 1099511627776 := root129_rup_cert (-116576503019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P07AtanUp = N3.frac (-116576503019) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116576503019 : Int) * 1099511627776 = (-116576503019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P07AtanRatio) = q11EdgeS002G021082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P07AtanH0 : Rat := ((188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS002G021082P07AtanH1 : Rat := ((2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677 : Rat) / (231 * 2 ^ 304))
def q11EdgeS002G021082P07AtanH2 : Rat := ((32950264041433691006844464655974845620262399167424937558894380574855237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G021082P07AtanH3 : Rat := ((62254875778697341400269143109522108394654980631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G021082P07AtanH4 : Rat := ((823492080390848268730271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G021082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P07AtanP1 : Rat := ((849380066023254320025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G021082P07AtanP2 : Rat := ((721446496557667867755780006699825116000625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G021082P07AtanP3 : Rat := ((612782272878397454032350763436630186036362895900261281850015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G021082P07AtanP4 : Rat := ((520485047395333074559391189888168845589166662073379926063311309992788237395000390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G021082P07AtanP5 : Rat := ((442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G021082P07AtanP6 : Rat := ((375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G021082P07AtanH6_exact : hsum (-q11EdgeS002G021082P07AtanDown ^ 2) 6 0 = q11EdgeS002G021082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge8 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (-849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P07AtanH5_exact : hsum (-q11EdgeS002G021082P07AtanDown ^ 2) 5 1 = q11EdgeS002G021082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge8 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (-849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-849380066023254320025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH6)) = q11EdgeS002G021082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P07AtanDown ^ 2) 5 0 q11EdgeS002G021082P07AtanH6 q11EdgeS002G021082P07AtanH5 q11EdgeS002G021082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_603c7b25e6da0b21 : q11EdgeS002G021082P07AtanH4 = N3.frac (823492080390848268730271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanH4_exact : hsum (-q11EdgeS002G021082P07AtanDown ^ 2) 4 2 = q11EdgeS002G021082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge8 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (-849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P07AtanH4 = N3.frac (823492080390848268730271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_603c7b25e6da0b21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-849380066023254320025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-849380066023254320025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH5) = N3.frac (-849380066023254320025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-849380066023254320025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823492080390848268730271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH5)) = N3.frac (823492080390848268730271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823492080390848268730271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823492080390848268730271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH5)) = q11EdgeS002G021082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P07AtanDown ^ 2) 4 1 q11EdgeS002G021082P07AtanH5 q11EdgeS002G021082P07AtanH4 q11EdgeS002G021082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2f7125a426b13822 : q11EdgeS002G021082P07AtanH3 = N3.frac (62254875778697341400269143109522108394654980631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanH3_exact : hsum (-q11EdgeS002G021082P07AtanDown ^ 2) 3 3 = q11EdgeS002G021082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge8 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (-849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P07AtanH3 = N3.frac (62254875778697341400269143109522108394654980631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2f7125a426b13822
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P07AtanH4 = N3.frac (823492080390848268730271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_603c7b25e6da0b21
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-849380066023254320025 : Int) * (823492080390848268730271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-77717528623556195185062792322239658026552975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH4) = N3.frac (-77717528623556195185062792322239658026552975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-77717528623556195185062792322239658026552975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62254875778697341400269143109522108394654980631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH4)) = N3.frac (62254875778697341400269143109522108394654980631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62254875778697341400269143109522108394654980631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62254875778697341400269143109522108394654980631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH4)) = q11EdgeS002G021082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P07AtanDown ^ 2) 3 2 q11EdgeS002G021082P07AtanH4 q11EdgeS002G021082P07AtanH3 q11EdgeS002G021082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10a1de11a34aaf57 : q11EdgeS002G021082P07AtanH2 = N3.frac (32950264041433691006844464655974845620262399167424937558894380574855237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanH2_exact : hsum (-q11EdgeS002G021082P07AtanDown ^ 2) 2 4 = q11EdgeS002G021082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge8 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (-849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P07AtanH2 = N3.frac (32950264041433691006844464655974845620262399167424937558894380574855237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10a1de11a34aaf57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P07AtanH3 = N3.frac (62254875778697341400269143109522108394654980631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2f7125a426b13822
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-849380066023254320025 : Int) * (62254875778697341400269143109522108394654980631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-52878050499179444037059586246667873931712552229009547565053450435775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH3) = N3.frac (-52878050499179444037059586246667873931712552229009547565053450435775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-52878050499179444037059586246667873931712552229009547565053450435775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32950264041433691006844464655974845620262399167424937558894380574855237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH3)) = N3.frac (32950264041433691006844464655974845620262399167424937558894380574855237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32950264041433691006844464655974845620262399167424937558894380574855237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32950264041433691006844464655974845620262399167424937558894380574855237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH3)) = q11EdgeS002G021082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P07AtanDown ^ 2) 2 3 q11EdgeS002G021082P07AtanH3 q11EdgeS002G021082P07AtanH2 q11EdgeS002G021082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd017cb6f5e0f6f4 : q11EdgeS002G021082P07AtanH1 = N3.frac (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanH1_exact : hsum (-q11EdgeS002G021082P07AtanDown ^ 2) 1 5 = q11EdgeS002G021082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge8 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (-849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P07AtanH1 = N3.frac (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cd017cb6f5e0f6f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P07AtanH2 = N3.frac (32950264041433691006844464655974845620262399167424937558894380574855237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_10a1de11a34aaf57
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-849380066023254320025 : Int) * (32950264041433691006844464655974845620262399167424937558894380574855237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-5597459489399322237388981350343341462757625626109857993706636182571966270913493829849044185 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH2) = N3.frac (-5597459489399322237388981350343341462757625626109857993706636182571966270913493829849044185) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-5597459489399322237388981350343341462757625626109857993706636182571966270913493829849044185 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH2)) = N3.frac (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH2)) = q11EdgeS002G021082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P07AtanDown ^ 2) 1 4 q11EdgeS002G021082P07AtanH2 q11EdgeS002G021082P07AtanH1 q11EdgeS002G021082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5b674d9c8385837 : q11EdgeS002G021082P07AtanH0 = N3.frac (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanH0_exact : hsum (-q11EdgeS002G021082P07AtanDown ^ 2) 0 6 = q11EdgeS002G021082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge8 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (-849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P07AtanH0 = N3.frac (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b5b674d9c8385837
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P07AtanH1 = N3.frac (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cd017cb6f5e0f6f4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-849380066023254320025 : Int) * (2492835944375888891570558144069323870027136184118103886802605125056881862495690340528398434677 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-705788386339711346783735846414954700416360822305401920475664326757552241234190087770888788560731851160896005168975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH1) = N3.frac (-705788386339711346783735846414954700416360822305401920475664326757552241234190087770888788560731851160896005168975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-705788386339711346783735846414954700416360822305401920475664326757552241234190087770888788560731851160896005168975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH1)) = N3.frac (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P07AtanDown ^ 2)) * q11EdgeS002G021082P07AtanH1)) = q11EdgeS002G021082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P07AtanDown ^ 2) 0 5 q11EdgeS002G021082P07AtanH1 q11EdgeS002G021082P07AtanH0 q11EdgeS002G021082P07AtanH1_exact hBridge33
theorem q11EdgeS002G021082P07AtanP0_exact : (q11EdgeS002G021082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_632a35e6c6af0bc0 : q11EdgeS002G021082P07AtanP1 = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanP1_exact : (q11EdgeS002G021082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P07AtanP1 = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_632a35e6c6af0bc0
  have hBridge2 : q11EdgeS002G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge10 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (849380066023254320025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07AtanP0 * (q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (849380066023254320025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (849380066023254320025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P07AtanP0 * (q11EdgeS002G021082P07AtanDown ^ 2)) = q11EdgeS002G021082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07AtanDown ^ 2) 0 q11EdgeS002G021082P07AtanP0 q11EdgeS002G021082P07AtanP1 q11EdgeS002G021082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_346a11fe3e78dc15 : q11EdgeS002G021082P07AtanP2 = N3.frac (721446496557667867755780006699825116000625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanP2_exact : (q11EdgeS002G021082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P07AtanP2 = N3.frac (721446496557667867755780006699825116000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_346a11fe3e78dc15
  have hBridge2 : q11EdgeS002G021082P07AtanP1 = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_632a35e6c6af0bc0
  have hBridge3 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge10 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (849380066023254320025 : Int) * (849380066023254320025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (721446496557667867755780006699825116000625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07AtanP1 * (q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (721446496557667867755780006699825116000625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (721446496557667867755780006699825116000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (721446496557667867755780006699825116000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P07AtanP1 * (q11EdgeS002G021082P07AtanDown ^ 2)) = q11EdgeS002G021082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07AtanDown ^ 2) 1 q11EdgeS002G021082P07AtanP1 q11EdgeS002G021082P07AtanP2 q11EdgeS002G021082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_de16e97ee353bc63 : q11EdgeS002G021082P07AtanP3 = N3.frac (612782272878397454032350763436630186036362895900261281850015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanP3_exact : (q11EdgeS002G021082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P07AtanP3 = N3.frac (612782272878397454032350763436630186036362895900261281850015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de16e97ee353bc63
  have hBridge2 : q11EdgeS002G021082P07AtanP2 = N3.frac (721446496557667867755780006699825116000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_346a11fe3e78dc15
  have hBridge3 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge10 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (721446496557667867755780006699825116000625 : Int) * (849380066023254320025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (612782272878397454032350763436630186036362895900261281850015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07AtanP2 * (q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (612782272878397454032350763436630186036362895900261281850015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (612782272878397454032350763436630186036362895900261281850015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (612782272878397454032350763436630186036362895900261281850015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P07AtanP2 * (q11EdgeS002G021082P07AtanDown ^ 2)) = q11EdgeS002G021082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07AtanDown ^ 2) 2 q11EdgeS002G021082P07AtanP2 q11EdgeS002G021082P07AtanP3 q11EdgeS002G021082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c954c79498f766d9 : q11EdgeS002G021082P07AtanP4 = N3.frac (520485047395333074559391189888168845589166662073379926063311309992788237395000390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanP4_exact : (q11EdgeS002G021082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P07AtanP4 = N3.frac (520485047395333074559391189888168845589166662073379926063311309992788237395000390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c954c79498f766d9
  have hBridge2 : q11EdgeS002G021082P07AtanP3 = N3.frac (612782272878397454032350763436630186036362895900261281850015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de16e97ee353bc63
  have hBridge3 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge10 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (612782272878397454032350763436630186036362895900261281850015625 : Int) * (849380066023254320025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (520485047395333074559391189888168845589166662073379926063311309992788237395000390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07AtanP3 * (q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (520485047395333074559391189888168845589166662073379926063311309992788237395000390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (520485047395333074559391189888168845589166662073379926063311309992788237395000390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (520485047395333074559391189888168845589166662073379926063311309992788237395000390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P07AtanP3 * (q11EdgeS002G021082P07AtanDown ^ 2)) = q11EdgeS002G021082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07AtanDown ^ 2) 3 q11EdgeS002G021082P07AtanP3 q11EdgeS002G021082P07AtanP4 q11EdgeS002G021082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2745199b7298406f : q11EdgeS002G021082P07AtanP5 = N3.frac (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanP5_exact : (q11EdgeS002G021082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P07AtanP5 = N3.frac (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2745199b7298406f
  have hBridge2 : q11EdgeS002G021082P07AtanP4 = N3.frac (520485047395333074559391189888168845589166662073379926063311309992788237395000390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c954c79498f766d9
  have hBridge3 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge10 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (520485047395333074559391189888168845589166662073379926063311309992788237395000390625 : Int) * (849380066023254320025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07AtanP4 * (q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P07AtanP4 * (q11EdgeS002G021082P07AtanDown ^ 2)) = q11EdgeS002G021082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07AtanDown ^ 2) 4 q11EdgeS002G021082P07AtanP4 q11EdgeS002G021082P07AtanP5 q11EdgeS002G021082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_469dfaa09705690e : q11EdgeS002G021082P07AtanP6 = N3.frac (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanP6_exact : (q11EdgeS002G021082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P07AtanP6 = N3.frac (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_469dfaa09705690e
  have hBridge2 : q11EdgeS002G021082P07AtanP5 = N3.frac (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2745199b7298406f
  have hBridge3 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29144125755 : Int) * (-29144125755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (849380066023254320025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P07AtanDown ^ 2) = (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanDown) := pow_two q11EdgeS002G021082P07AtanDown
  have hBridge10 : (q11EdgeS002G021082P07AtanDown ^ 2) = N3.frac (849380066023254320025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442089623920764660821596977794302655284495210613452429675645887494308012216363377973527292668593759765625 : Int) * (849380066023254320025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P07AtanP5 * (q11EdgeS002G021082P07AtanDown ^ 2)) = N3.frac (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P07AtanP5 * (q11EdgeS002G021082P07AtanDown ^ 2)) = q11EdgeS002G021082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P07AtanDown ^ 2) 5 q11EdgeS002G021082P07AtanP5 q11EdgeS002G021082P07AtanP6 q11EdgeS002G021082P07AtanP5_exact hBridge19
def q11EdgeS002G021082P07AtanSeries : QI := ⟨((-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055 : Rat) / (1001 * 2 ^ 494)), ((-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS002G021082P07AtanShifted : QI := ⟨((3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549 : Rat) / (477313995361328125 * 2 ^ 494)), ((3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G021082P07AtanPositive : QI := ⟨((34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077 : Rat) / (477313995361328125 * 2 ^ 494)), ((34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G021082P07AtanValue : QI := ⟨((1573894533735 : Rat) / 1099511627776), ((1573894533737 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0ea3cbd2c0b621ef : q11EdgeS002G021082P07AtanSeries.lo = N3.frac (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb9d70e2c4ee1f31 : q11EdgeS002G021082P07AtanSeries.hi = N3.frac (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanSeries_exact : atser q11EdgeS002G021082P07AtanRatio = q11EdgeS002G021082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P07AtanRatio q11EdgeS002G021082P07AtanDown q11EdgeS002G021082P07AtanUp q11EdgeS002G021082P07AtanH0 q11EdgeS002G021082P07AtanP6 q11EdgeS002G021082P07AtanSeries
    q11EdgeS002G021082P07AtanDown_exact q11EdgeS002G021082P07AtanUp_exact q11EdgeS002G021082P07AtanH0_exact q11EdgeS002G021082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P07AtanDown = N3.frac (-29144125755) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G021082P07AtanUp = N3.frac (-116576503019) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P07AtanH0 = N3.frac (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b5b674d9c8385837
  have hBridge7 : q11EdgeS002G021082P07AtanP6 = N3.frac (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_469dfaa09705690e
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-29144125755 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29144125754 rfl
  have hBridge11 : q11EdgeS002G021082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-29144125755 : Int) * (188916366433808719862309144635526186736529884416809560169025497681174983784096135979660267563072924670221001198182577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (-5505802340524582215282703995944258826845040003759112657452318160221624623563783556000798960035144710824562762561838701537970635 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanH0) = N3.frac (-5505802340524582215282703995944258826845040003759112657452318160221624623563783556000798960035144710824562762561838701537970635) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G021082P07AtanDown) = N3.frac (29144125755) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29144125755) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29144125755 : Int) * (375502113954014759973501011889781319322721323335231034253945461882335190457031316145138481632737923438702022587557812744140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10943680830344146451793853958135536969791201676101989284275699146010335803741596601707077740594271765655093780264635392947976014404296875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G021082P07AtanDown) * q11EdgeS002G021082P07AtanP6) = N3.frac (10943680830344146451793853958135536969791201676101989284275699146010335803741596601707077740594271765655093780264635392947976014404296875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10943680830344146451793853958135536969791201676101989284275699146010335803741596601707077740594271765655093780264635392947976014404296875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10943680830344146451793853958135536969791201676101989284275699146010335803741596601707077740594271765655093780264635392947976014404296875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G021082P07AtanDown) * q11EdgeS002G021082P07AtanP6) / (13 : Rat)) = N3.frac (10943680830344146451793853958135536969791201676101989284275699146010335803741596601707077740594271765655093780264635392947976014404296875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-5505802340524582215282703995944258826845040003759112657452318160221624623563783556000798960035144710824562762561838701537970635 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10943680830344146451793853958135536969791201676101989284275699146010335803741596601707077740594271765655093780264635392947976014404296875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanH0) - (((-q11EdgeS002G021082P07AtanDown) * q11EdgeS002G021082P07AtanP6) / (13 : Rat))) = N3.frac (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-5505802340524582215282703995944258826845040003759112657452318160221624623563783556000798960035144710824562762561838701537970635 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10943680830344146451793853958135536969791201676101989284275699146010335803741596601707077740594271765655093780264635392947976014404296875 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (-5408086618312451993303603148077270116954137459400578829232539835197327592519996198762707834062554903000085358726118367023930713306631968847302415068305 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanH0) + (((-q11EdgeS002G021082P07AtanDown) * q11EdgeS002G021082P07AtanP6) / (13 : Rat))) = N3.frac (-5408086618312451993303603148077270116954137459400578829232539835197327592519996198762707834062554903000085358726118367023930713306631968847302415068305) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-116576503019 : Int) * 274877906944 - (-29144125755 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G021082P07AtanUp - q11EdgeS002G021082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-5408086618312451993303603148077270116954137459400578829232539835197327592519996198762707834062554903000085358726118367023930713306631968847302415068305 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanH0) + (((-q11EdgeS002G021082P07AtanDown) * q11EdgeS002G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P07AtanUp - q11EdgeS002G021082P07AtanDown)) = N3.frac (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G021082P07AtanSeries.lo = N3.frac (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ea3cbd2c0b621ef
  have hBridge53 : q11EdgeS002G021082P07AtanSeries.hi = N3.frac (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb9d70e2c4ee1f31
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanH0) - (((-q11EdgeS002G021082P07AtanDown) * q11EdgeS002G021082P07AtanP6) / (13 : Rat))) = q11EdgeS002G021082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G021082P07AtanDown * q11EdgeS002G021082P07AtanH0) + (((-q11EdgeS002G021082P07AtanDown) * q11EdgeS002G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P07AtanUp - q11EdgeS002G021082P07AtanDown)) = q11EdgeS002G021082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_70016c90d0b04ff7 : q11EdgeS002G021082P07AtanShifted.lo = N3.frac (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5174768efdc1a79 : q11EdgeS002G021082P07AtanShifted.hi = N3.frac (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanShifted_exact : atanS q11EdgeS002G021082P07AtanReduced = q11EdgeS002G021082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P07AtanReduced q11EdgeS002G021082P07AtanRatio q11EdgeS002G021082P07AtanIndex q11EdgeS002G021082P07AtanSeries q11EdgeS002G021082P07AtanShifted
    q11EdgeS002G021082P07AtanIndex_exact q11EdgeS002G021082P07AtanRatio_exact q11EdgeS002G021082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G021082P07AtanSeries.lo = N3.frac (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ea3cbd2c0b621ef
  have hBridge9 : q11EdgeS002G021082P07AtanSeries.hi = N3.frac (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb9d70e2c4ee1f31
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (-5408086618314137320151476146630846370463690332093926674290659541547106050188481790476484039939217792972136876578029251466091467157145957153520676787055 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G021082P07AtanSeries.lo) = N3.frac (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (-5408086618265887797270329388241118236525600336911747149101467490983454204399687723409011109502585799527158809662033676839746876883498008128566845746321 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G021082P07AtanSeries.hi) = N3.frac (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G021082P07AtanShifted.lo = N3.frac (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70016c90d0b04ff7
  have hBridge21 : q11EdgeS002G021082P07AtanShifted.hi = N3.frac (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c5174768efdc1a79
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G021082P07AtanSeries.lo) = q11EdgeS002G021082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G021082P07AtanSeries.hi) = q11EdgeS002G021082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G021082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_776d4e6367aba0f5 : q11EdgeS002G021082P07AtanPositive.lo = N3.frac (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce2098a67430ed74 : q11EdgeS002G021082P07AtanPositive.hi = N3.frac (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P07AtanPositive_exact : atanP q11EdgeS002G021082P07AtanMagnitude = q11EdgeS002G021082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P07AtanMagnitude q11EdgeS002G021082P07AtanReduced q11EdgeS002G021082P07AtanShifted q11EdgeS002G021082P07AtanPositive
    q11EdgeS002G021082P07AtanReduced_exact q11EdgeS002G021082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P07AtanMagnitude = N3.frac (796025159628183064787) (111647772081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (111647772081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111647772081249999999 rfl
  have hInt7 : (1 : Int) * 111647772081250000000 < (796025159628183064787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684377387546933064786 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P07AtanShifted.lo = N3.frac (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70016c90d0b04ff7
  have hBridge24 : q11EdgeS002G021082P07AtanShifted.hi = N3.frac (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c5174768efdc1a79
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3401899503919688015502956942857580708944012985261385914744475560094877217655585040076578520913704958882896210244515954008442976469330145107620059669686231141323361083 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P07AtanShifted.hi) = N3.frac (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3401899503896680850078828168051091087872464482632073465685242426508739223731053925891373959796811324389583203132220200509306640924022419441473348154707833079833572549 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P07AtanShifted.lo) = N3.frac (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P07AtanPositive.lo = N3.frac (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_776d4e6367aba0f5
  have hBridge46 : q11EdgeS002G021082P07AtanPositive.hi = N3.frac (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce2098a67430ed74
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P07AtanShifted.hi) = q11EdgeS002G021082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P07AtanShifted.lo) = q11EdgeS002G021082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P07AtanValue_exact : atanI q11EdgeS002G021082P07AtanArgument = q11EdgeS002G021082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P07AtanArgument q11EdgeS002G021082P07AtanMagnitude q11EdgeS002G021082P07AtanPositive q11EdgeS002G021082P07AtanValue
    q11EdgeS002G021082P07AtanMagnitude_exact q11EdgeS002G021082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P07AtanArgument = N3.frac (796025159628183064787) (111647772081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (111647772081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111647772081249999999 rfl
  have hInt7 : (0 : Int) * 111647772081250000000 ≤ (796025159628183064787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796025159628183064787 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P07AtanPositive.lo = N3.frac (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_776d4e6367aba0f5
  have hBridge10 : q11EdgeS002G021082P07AtanPositive.hi = N3.frac (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce2098a67430ed74
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1573894533735 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4778475329919420535149947166520680362295983438282137117602345377077381075082398764671660807301482651814934119758353457831005281808686355255023422057516167019733450752 rfl
  have hInt13 : (34946028520843341351183931307959278524649650942207481118789743848391769120291832677116332831965579779761526257963845205439103186830899456300596251166878839778344187077 : Int) * 1099511627776 < ((1573894533735 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19634573879973612461826449919596190513128600474277520085600905533742908851156549561425420514312231903895899927527021772781052715495747813429323969942483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P07AtanPositive.lo) = N3.frac (1573894533735) 1099511627776 := root129_rdn_cert (1573894533735 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1573894533737 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5662072160234079531022889719967523205802666058609434330096794186590345055831499308786181397869895257868572537818037233234698699563753268981642653286837324190995972095 rfl
  have hInt17 : (34946028520866348516730125328815233310706081430267377922226099901540705400232380045855638842713668155885324671684209531716793692612634058119803252668379408683255712571 : Int) * 1099511627776 ≤ (1573894533737 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18750977049658953465953507366149347669621917853950222873106456724229944870407449017310899923743819297842261509467337997377359297740680899702704738713162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS002G021082P07AtanPositive.hi) = N3.frac (1573894533737) 1099511627776 := root129_rup_cert (1573894533737 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P07AtanValue.lo = N3.frac (1573894533735) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082P07AtanValue.hi = N3.frac (1573894533737) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1573894533735 : Int) * 1099511627776 = (1573894533735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P07AtanPositive.lo) = q11EdgeS002G021082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1573894533737 : Int) * 1099511627776 = (1573894533737 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P07AtanPositive.hi) = q11EdgeS002G021082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P07 : EV := ⟨⟨((-192667446075 : Rat) / 274877906944), ((-770669784297 : Rat) / 1099511627776)⟩, ⟨((539976587129 : Rat) / 2199023255552), ((134994146783 : Rat) / 549755813888)⟩, ⟨((1573894533735 : Rat) / 1099511627776), ((1573894533737 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082P07AtU_exact : edge q11EdgeS002G021082P07U q11EdgeS002G021082Y = q11EdgeS002G021082P07 := by
  refine q11Edge082_exact q11EdgeS002G021082P07U q11EdgeS002G021082Y q11EdgeS002G021082P07LogArgument q11EdgeS002G021082P07AtanArgument q11EdgeS002G021082P07LogValue q11EdgeS002G021082P07AtanValue q11EdgeS002G021082P07
    q11EdgeS002G021082P07LogArgument_exact q11EdgeS002G021082P07AtanArgument_exact q11EdgeS002G021082P07LogValue_exact q11EdgeS002G021082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P07U = N3.frac (796025159628183064787) (628803199789693330625) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (628803199789693330625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628803199789693330624 rfl
  have hInt18 : (0 : Int) * 628803199789693330625 ≤ (796025159628183064787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796025159628183064787 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P07LogValue.lo = N3.frac (539976587129) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G021082P07LogValue.hi = N3.frac (134994146783) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (539976587129 : Int) * (2199023255552 : Int) = (539976587129 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.lo) = N3.frac (539976587129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (134994146783 : Int) * (549755813888 : Int) = (134994146783 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.hi) = N3.frac (134994146783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P07AtanValue.lo = N3.frac (1573894533735) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082P07AtanValue.hi = N3.frac (1573894533737) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((539976587129 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1659046668423 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1659046668423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (796025159628183064787 : Int) * (-1659046668423 : Int) * (1382752859503046109646689402880000 : Int) = (-1320642889062023875051621916120901 : Int) * 628803199789693330625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1320642889062023875051621916120901) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1573894533735 : Int) * (8642205371894038185291808768 : Int) = (2196522727279631491074609375 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.lo) = N3.frac (2196522727279631491074609375) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1320642889062023875051621916120901 : Int) * 8642205371894038185291808768 + (2196522727279631491074609375 : Int) * 1382752859503046109646689402880000) * (1382752859503046109646689402880000 : Int) = (-969199252697282836479684416120901 : Int) * 1382752859503046109646689402880000 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.lo)) = N3.frac (-969199252697282836479684416120901) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((134994146783 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414761667105 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.hi) - (1 : Rat)) = N3.frac (-414761667105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628803199789693330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69137642975152305482334470144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (796025159628183064787 : Int) * (-414761667105 : Int) * (69137642975152305482334470144000 : Int) = (-66032144452981789978636868346327 : Int) * 628803199789693330625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.hi) - (1 : Rat))) = N3.frac (-66032144452981789978636868346327) (69137642975152305482334470144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1573894533737 : Int) * (8642205371894038185291808768 : Int) = (2196522727282422685376640625 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.hi) = N3.frac (2196522727282422685376640625) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69137642975152305482334470144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69137642975152305482334470144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66032144452981789978636868346327 : Int) * 8642205371894038185291808768 + (2196522727282422685376640625 : Int) * 69137642975152305482334470144000) * (69137642975152305482334470144000 : Int) = (-48459962634722408495623743346327 : Int) * 69137642975152305482334470144000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.hi)) = N3.frac (-48459962634722408495623743346327) (69137642975152305482334470144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1382752859503046109646689402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-770669784300 : Int) * 1382752859503046109646689402880000 ≤ (-969199252697282836479684416120901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 948540404324025402753404658253824 rfl
  have hInt80 : (-969199252697282836479684416120901 : Int) * 1099511627776 < ((-770669784300 : Int)+1) * 1382752859503046109646689402880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434212455179020706893284744626175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.lo))) = N3.frac (-770669784300) 1099511627776 := root129_rdn_cert (-770669784300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69137642975152305482334470144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-770669784297 : Int)-1) * 69137642975152305482334470144000 < (-48459962634722408495623743346327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64989176841635536212151918133247 rfl
  have hInt84 : (-48459962634722408495623743346327 : Int) * 1099511627776 ≤ (-770669784297 : Int) * 69137642975152305482334470144000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4148466133516769270182552010752 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.hi))) = N3.frac (-770669784297) 1099511627776 := root129_rup_cert (-770669784297 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P07.g.lo = N3.frac (-192667446075) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-770669784300 : Int) * 274877906944 = (-192667446075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.lo))) = q11EdgeS002G021082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P07.g.hi = N3.frac (-770669784297) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-770669784297 : Int) * 1099511627776 = (-770669784297 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P07AtanValue.hi))) = q11EdgeS002G021082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P07.l.lo = N3.frac (539976587129) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (539976587129 : Int) * 2199023255552 = (539976587129 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.lo) = q11EdgeS002G021082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P07.l.hi = N3.frac (134994146783) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (134994146783 : Int) * 549755813888 = (134994146783 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P07LogValue.hi) = q11EdgeS002G021082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P07.a.lo = N3.frac (1573894533735) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1573894533735 : Int) * 1099511627776 = (1573894533735 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082P07AtanValue.lo = q11EdgeS002G021082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P07.a.hi = N3.frac (1573894533737) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1573894533737 : Int) * 1099511627776 = (1573894533737 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082P07AtanValue.hi = q11EdgeS002G021082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P07_exact : edge (q11EdgeS002G021082X - pinnedEdge 7) q11EdgeS002G021082Y = q11EdgeS002G021082P07 := by
  rw [q11EdgeS002G021082P07U_exact]
  exact q11EdgeS002G021082P07AtU_exact

end Li2Lean.P0.Q11Data
end
