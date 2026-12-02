/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082P00U : Rat := ((107690901177819387951 : Rat) / 50322585762570245000)
def q11EdgeS002G024082P00LogArgument : Rat := ((11681913796365592329268202433268243978401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082P00AtanArgument : Rat := ((11965655686424376439 : Rat) / 1021881585000000000)
theorem q11EdgeS002G024082P00U_exact : q11EdgeS002G024082X - pinnedEdge 0 = q11EdgeS002G024082P00U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (8 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (107690901177819387951 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 0) = N3.frac (107690901177819387951) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P00U = N3.frac (107690901177819387951) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (107690901177819387951 : Int) * 50322585762570245000 = (107690901177819387951 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 0) = q11EdgeS002G024082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P00LogArgument_exact : q11EdgeS002G024082P00U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P00LogArgument := by
  have hBridge1 : q11EdgeS002G024082P00U = N3.frac (107690901177819387951) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107690901177819387951 : Int) * (107690901177819387951 : Int) * (2532362637831237526480028559360025000000 : Int) = (11597330196490861239043202433268243978401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082P00U * q11EdgeS002G024082P00U) = N3.frac (11597330196490861239043202433268243978401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00U ^ 2) = (q11EdgeS002G024082P00U * q11EdgeS002G024082P00U) := pow_two q11EdgeS002G024082P00U
  have hBridge8 : (q11EdgeS002G024082P00U ^ 2) = N3.frac (11597330196490861239043202433268243978401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11597330196490861239043202433268243978401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (11681913796365592329268202433268243978401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P00U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (11681913796365592329268202433268243978401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P00LogArgument = N3.frac (11681913796365592329268202433268243978401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11681913796365592329268202433268243978401 : Int) * 2532362637831237526480028559360025000000 = (11681913796365592329268202433268243978401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082P00U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P00AtanArgument_exact : q11EdgeS002G024082P00U / q11EdgeS002G024082Y = q11EdgeS002G024082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P00U = N3.frac (107690901177819387951) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1021881585000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (107690901177819387951 : Int) * 10064517152514049 * (1021881585000000000 : Int) = (11965655686424376439 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P00U / q11EdgeS002G024082Y) = N3.frac (11965655686424376439) (1021881585000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P00AtanArgument = N3.frac (11965655686424376439) (1021881585000000000) := rfl
  have hInt10 : (1021881585000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021881585000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11965655686424376439 : Int) * 1021881585000000000 = (11965655686424376439 : Int) * 1021881585000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P00U / q11EdgeS002G024082Y) = q11EdgeS002G024082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P00LogK : Int := 2
def q11EdgeS002G024082P00LogDown : Rat := ((1268025347347 : Rat) / 1099511627776)
def q11EdgeS002G024082P00LogUp : Rat := ((317006336837 : Rat) / 274877906944)
def q11EdgeS002G024082P00LogY : Rat := ((168513719571 : Rat) / 2367536975123)
theorem q11EdgeS002G024082P00LogK_exact : logRed q11EdgeS002G024082P00LogArgument = q11EdgeS002G024082P00LogK := by
  have hBridge1 : q11EdgeS002G024082P00LogArgument = N3.frac (11681913796365592329268202433268243978401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (472957969239936659123670230277193581601 : Int) * 11681913796365592329268202433268243978401 + (-2181778448088631066580813217331002457379 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P00LogArgument.num = (11681913796365592329268202433268243978401 : Int) ∧ q11EdgeS002G024082P00LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (472957969239936659123670230277193581601) (-2181778448088631066580813217331002457379) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 11681913796365592329268202433268243978401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11681913796365592329268202433268243978401 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11681913796365592329268202433268243978401 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20258901102649900211840228474880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11681913796365592329268202433268243978401 : Int) * 1 * (20258901102649900211840228474880200000000 : Int) = (11681913796365592329268202433268243978401 : Int) * 2532362637831237526480028559360025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P00LogArgument / pow2z (3 : Int)) = N3.frac (11681913796365592329268202433268243978401) (20258901102649900211840228474880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20258901102649900211840228474880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20258901102649900211840228474880199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (11681913796365592329268202433268243978401 : Int) * 3 ≤ (4 : Int) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45989863021502823859556306599716068064797 rfl
  have hBridge42 : (q11EdgeS002G024082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (20258901102649900211840228474880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20258901102649900211840228474880199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (11681913796365592329268202433268243978401 : Int) * 3 < (2 : Int) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5472060816203023435875849649955668064796 rfl
  have hBridge46 : (q11EdgeS002G024082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11681913796365592329268202433268243978401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G024082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS002G024082P00LogDown_exact : rdn (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK) = q11EdgeS002G024082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogArgument = N3.frac (11681913796365592329268202433268243978401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11681913796365592329268202433268243978401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (11681913796365592329268202433268243978401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK) = N3.frac (11681913796365592329268202433268243978401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10129450551324950105920114237440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1268025347347 : Int) * 10129450551324950105920114237440100000000 ≤ (11681913796365592329268202433268243978401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2763705625303327316348117734378995666176 rfl
  have hInt18 : (11681913796365592329268202433268243978401 : Int) * 1099511627776 < ((1268025347347 : Int)+1) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7365744926021622789571996503061104333823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK)) = N3.frac (1268025347347) 1099511627776 := root129_rdn_cert (1268025347347 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P00LogDown = N3.frac (1268025347347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268025347347 : Int) * 1099511627776 = (1268025347347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK)) = q11EdgeS002G024082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P00LogUp_exact : rup (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK) = q11EdgeS002G024082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogArgument = N3.frac (11681913796365592329268202433268243978401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11681913796365592329268202433268243978401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (11681913796365592329268202433268243978401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK) = N3.frac (11681913796365592329268202433268243978401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10129450551324950105920114237440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1268025347348 : Int)-1) * 10129450551324950105920114237440100000000 < (11681913796365592329268202433268243978401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2763705625303327316348117734378995666175 rfl
  have hInt18 : (11681913796365592329268202433268243978401 : Int) * 1099511627776 ≤ (1268025347348 : Int) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7365744926021622789571996503061104333824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK)) = N3.frac (1268025347348) 1099511627776 := root129_rup_cert (1268025347348 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P00LogUp = N3.frac (317006336837) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268025347348 : Int) * 274877906944 = (317006336837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P00LogArgument / pow2z q11EdgeS002G024082P00LogK)) = q11EdgeS002G024082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P00LogY_exact : logCoordinate q11EdgeS002G024082P00LogDown = q11EdgeS002G024082P00LogY := by
  have hBridge1 : q11EdgeS002G024082P00LogDown = N3.frac (1268025347347) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1268025347347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (168513719571 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P00LogDown - (1 : Rat)) = N3.frac (168513719571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1268025347347 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2367536975123 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P00LogDown + (1 : Rat)) = N3.frac (2367536975123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168513719571 : Int) * 1099511627776 * (2367536975123 : Int) = (168513719571 : Int) * 1099511627776 * (2367536975123 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P00LogDown - (1 : Rat)) / (q11EdgeS002G024082P00LogDown + (1 : Rat))) = N3.frac (168513719571) (2367536975123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P00LogDown = ((q11EdgeS002G024082P00LogDown - (1 : Rat)) / (q11EdgeS002G024082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P00LogDown = N3.frac (168513719571) (2367536975123) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt23 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168513719571 : Int) * 2367536975123 = (168513719571 : Int) * 2367536975123 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P00LogDown = q11EdgeS002G024082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P00LogH0 : Rat := ((2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828 : Rat) / 2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865)
def q11EdgeS002G024082P00LogH1 : Rat := ((381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729 : Rat) / 1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555)
def q11EdgeS002G024082P00LogH2 : Rat := ((13609628628577099982512100298723589563950677238000256262127785800301792485728 : Rat) / 67801819969605710334925048972280812748721863979285600923373574589910908550265)
def q11EdgeS002G024082P00LogH3 : Rat := ((346972242119149908450708679960786819225874707085735 : Rat) / 2419233605006201054690366230990079465511558030371357)
def q11EdgeS002G024082P00LogH4 : Rat := ((61913116477473094585332788 : Rat) / 554917901528881907365647771)
def q11EdgeS002G024082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P00LogP1 : Rat := ((28396873683653628424041 : Rat) / 5605231328574564720865129)
def q11EdgeS002G024082P00LogP2 : Rat := ((806382435005379992075648504942720321306769681 : Rat) / 31418618246833779931043717285585447604046208186641)
def q11EdgeS002G024082P00LogP3 : Rat := ((22898740147564807540554642210742989315284280206722374143296590300921 : Rat) / 176108623297677169701104023304625487659017828517624937463307985947820541689)
def q11EdgeS002G024082P00LogP4 : Rat := ((650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761 : Rat) / 987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881)
def q11EdgeS002G024082P00LogP5 : Rat := ((18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201 : Rat) / 5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649)
def q11EdgeS002G024082P00LogP6 : Rat := ((524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241 : Rat) / 31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721)
theorem q11EdgeS002G024082P00LogH6_exact : hsum (q11EdgeS002G024082P00LogY ^ 2) 6 0 = q11EdgeS002G024082P00LogH6 := by
  have hBridge1 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt2 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge6 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge8 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P00LogH5_exact : hsum (q11EdgeS002G024082P00LogY ^ 2) 5 1 = q11EdgeS002G024082P00LogH5 := by
  have hBridge1 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt2 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge6 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge8 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28396873683653628424041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5605231328574564720865129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH6)) = q11EdgeS002G024082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 5 0 q11EdgeS002G024082P00LogH6 q11EdgeS002G024082P00LogH5 q11EdgeS002G024082P00LogH6_exact hBridge32
theorem q11EdgeS002G024082P00LogH4_exact : hsum (q11EdgeS002G024082P00LogY ^ 2) 4 2 = q11EdgeS002G024082P00LogH4 := by
  have hBridge1 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt2 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge6 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge8 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogH4 = N3.frac (61913116477473094585332788) (554917901528881907365647771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61657544614320211929516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28396873683653628424041 : Int) * (1 : Int) * (61657544614320211929516419 : Int) = (28396873683653628424041 : Int) * 5605231328574564720865129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH5) = N3.frac (28396873683653628424041) (61657544614320211929516419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61657544614320211929516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (554917901528881907365647771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61657544614320211929516419 + (28396873683653628424041 : Int) * 9) * (554917901528881907365647771 : Int) = (61913116477473094585332788 : Int) * 9 * 61657544614320211929516419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH5)) = N3.frac (61913116477473094585332788) (554917901528881907365647771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (554917901528881907365647771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554917901528881907365647771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61913116477473094585332788 : Int) * 554917901528881907365647771 = (61913116477473094585332788 : Int) * 554917901528881907365647771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH5)) = q11EdgeS002G024082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 4 1 q11EdgeS002G024082P00LogH5 q11EdgeS002G024082P00LogH4 q11EdgeS002G024082P00LogH5_exact hBridge32
theorem q11EdgeS002G024082P00LogH3_exact : hsum (q11EdgeS002G024082P00LogY ^ 2) 3 3 = q11EdgeS002G024082P00LogH3 := by
  have hBridge1 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt2 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge6 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge8 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogH3 = N3.frac (346972242119149908450708679960786819225874707085735) (2419233605006201054690366230990079465511558030371357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P00LogH4 = N3.frac (61913116477473094585332788) (554917901528881907365647771) := rfl
  have hInt19 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (554917901528881907365647771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (345604800715171579241480890141439923644508290053051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28396873683653628424041 : Int) * (61913116477473094585332788 : Int) * (345604800715171579241480890141439923644508290053051 : Int) = (195348771996904172746827117049556511623773861812 : Int) * 5605231328574564720865129 * 554917901528881907365647771 := rfl
  have hBridge23 : ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH4) = N3.frac (195348771996904172746827117049556511623773861812) (345604800715171579241480890141439923644508290053051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (345604800715171579241480890141439923644508290053051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2419233605006201054690366230990079465511558030371357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 345604800715171579241480890141439923644508290053051 + (195348771996904172746827117049556511623773861812 : Int) * 7) * (2419233605006201054690366230990079465511558030371357 : Int) = (346972242119149908450708679960786819225874707085735 : Int) * 7 * 345604800715171579241480890141439923644508290053051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH4)) = N3.frac (346972242119149908450708679960786819225874707085735) (2419233605006201054690366230990079465511558030371357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2419233605006201054690366230990079465511558030371357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2419233605006201054690366230990079465511558030371357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346972242119149908450708679960786819225874707085735 : Int) * 2419233605006201054690366230990079465511558030371357 = (346972242119149908450708679960786819225874707085735 : Int) * 2419233605006201054690366230990079465511558030371357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH4)) = q11EdgeS002G024082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 3 2 q11EdgeS002G024082P00LogH4 q11EdgeS002G024082P00LogH3 q11EdgeS002G024082P00LogH4_exact hBridge32
theorem q11EdgeS002G024082P00LogH2_exact : hsum (q11EdgeS002G024082P00LogY ^ 2) 2 4 = q11EdgeS002G024082P00LogH2 := by
  have hBridge1 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt2 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge6 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge8 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogH2 = N3.frac (13609628628577099982512100298723589563950677238000256262127785800301792485728) (67801819969605710334925048972280812748721863979285600923373574589910908550265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P00LogH3 = N3.frac (346972242119149908450708679960786819225874707085735) (2419233605006201054690366230990079465511558030371357) := rfl
  have hInt19 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2419233605006201054690366230990079465511558030371357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13560363993921142066985009794456162549744372795857120184674714917982181710053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28396873683653628424041 : Int) * (346972242119149908450708679960786819225874707085735 : Int) * (13560363993921142066985009794456162549744372795857120184674714917982181710053 : Int) = (9852926931191583105418100853485402841260888428627215490614176463922155135 : Int) * 5605231328574564720865129 * 2419233605006201054690366230990079465511558030371357 := rfl
  have hBridge23 : ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH3) = N3.frac (9852926931191583105418100853485402841260888428627215490614176463922155135) (13560363993921142066985009794456162549744372795857120184674714917982181710053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13560363993921142066985009794456162549744372795857120184674714917982181710053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67801819969605710334925048972280812748721863979285600923373574589910908550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13560363993921142066985009794456162549744372795857120184674714917982181710053 + (9852926931191583105418100853485402841260888428627215490614176463922155135 : Int) * 5) * (67801819969605710334925048972280812748721863979285600923373574589910908550265 : Int) = (13609628628577099982512100298723589563950677238000256262127785800301792485728 : Int) * 5 * 13560363993921142066985009794456162549744372795857120184674714917982181710053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH3)) = N3.frac (13609628628577099982512100298723589563950677238000256262127785800301792485728) (67801819969605710334925048972280812748721863979285600923373574589910908550265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67801819969605710334925048972280812748721863979285600923373574589910908550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67801819969605710334925048972280812748721863979285600923373574589910908550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13609628628577099982512100298723589563950677238000256262127785800301792485728 : Int) * 67801819969605710334925048972280812748721863979285600923373574589910908550265 = (13609628628577099982512100298723589563950677238000256262127785800301792485728 : Int) * 67801819969605710334925048972280812748721863979285600923373574589910908550265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH3)) = q11EdgeS002G024082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 2 3 q11EdgeS002G024082P00LogH3 q11EdgeS002G024082P00LogH2 q11EdgeS002G024082P00LogH3_exact hBridge32
theorem q11EdgeS002G024082P00LogH1_exact : hsum (q11EdgeS002G024082P00LogY ^ 2) 1 5 = q11EdgeS002G024082P00LogH1 := by
  have hBridge1 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt2 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge6 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge8 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogH1 = N3.frac (381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729) (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P00LogH2 = N3.frac (13609628628577099982512100298723589563950677238000256262127785800301792485728) (67801819969605710334925048972280812748721863979285600923373574589910908550265) := rfl
  have hInt19 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67801819969605710334925048972280812748721863979285600923373574589910908550265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (380044885428006469141999491208834950792525769565928528742624602295818629315776973909443650053982209185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28396873683653628424041 : Int) * (13609628628577099982512100298723589563950677238000256262127785800301792485728 : Int) * (380044885428006469141999491208834950792525769565928528742624602295818629315776973909443650053982209185 : Int) = (386470905047140072342137747199711811758312057140352200146201228354619790521704674860857808624586848 : Int) * 5605231328574564720865129 * 67801819969605710334925048972280812748721863979285600923373574589910908550265 := rfl
  have hBridge23 : ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH2) = N3.frac (386470905047140072342137747199711811758312057140352200146201228354619790521704674860857808624586848) (380044885428006469141999491208834950792525769565928528742624602295818629315776973909443650053982209185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (380044885428006469141999491208834950792525769565928528742624602295818629315776973909443650053982209185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 380044885428006469141999491208834950792525769565928528742624602295818629315776973909443650053982209185 + (386470905047140072342137747199711811758312057140352200146201228354619790521704674860857808624586848 : Int) * 3) * (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 : Int) = (381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729 : Int) * 3 * 380044885428006469141999491208834950792525769565928528742624602295818629315776973909443650053982209185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH2)) = N3.frac (381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729) (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729 : Int) * 1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 = (381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729 : Int) * 1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH2)) = q11EdgeS002G024082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 1 4 q11EdgeS002G024082P00LogH2 q11EdgeS002G024082P00LogH1 q11EdgeS002G024082P00LogH2_exact hBridge32
theorem q11EdgeS002G024082P00LogH0_exact : hsum (q11EdgeS002G024082P00LogY ^ 2) 0 6 = q11EdgeS002G024082P00LogH0 := by
  have hBridge1 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt2 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge6 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge8 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P00LogH0 = N3.frac (2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828) (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P00LogH1 = N3.frac (381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729) (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555) := rfl
  have hInt19 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28396873683653628424041 : Int) * (381204298143147889359025904450434086227800705737349585343063205980882488687342087934026223479855969729 : Int) * (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) = (3608336767345602676916426567382779938897739494567064942670641825621400459925955646242380841829455556486996623436877357284963 : Int) * 5605231328574564720865129 * 1140134656284019407425998473626504852377577308697785586227873806887455887947330921728330950161946627555 := rfl
  have hBridge23 : ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH1) = N3.frac (3608336767345602676916426567382779938897739494567064942670641825621400459925955646242380841829455556486996623436877357284963) (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 + (3608336767345602676916426567382779938897739494567064942670641825621400459925955646242380841829455556486996623436877357284963 : Int) * 1) * (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) = (2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828 : Int) * 1 * 2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH1)) = N3.frac (2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828) (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828 : Int) * 2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 = (2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828 : Int) * 2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P00LogY ^ 2) * q11EdgeS002G024082P00LogH1)) = q11EdgeS002G024082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 0 5 q11EdgeS002G024082P00LogH1 q11EdgeS002G024082P00LogH0 q11EdgeS002G024082P00LogH1_exact hBridge32
theorem q11EdgeS002G024082P00LogP0_exact : (q11EdgeS002G024082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P00LogP0 := by
  have hBridge1 : q11EdgeS002G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P00LogP1_exact : (q11EdgeS002G024082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P00LogP1 := by
  have hBridge1 : q11EdgeS002G024082P00LogP1 = N3.frac (28396873683653628424041) (5605231328574564720865129) := rfl
  have hBridge2 : q11EdgeS002G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt4 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge8 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge10 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28396873683653628424041 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 1 * 5605231328574564720865129 := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogP0 * (q11EdgeS002G024082P00LogY ^ 2)) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28396873683653628424041 : Int) * 5605231328574564720865129 = (28396873683653628424041 : Int) * 5605231328574564720865129 := rfl
  have hBridge19 : (q11EdgeS002G024082P00LogP0 * (q11EdgeS002G024082P00LogY ^ 2)) = q11EdgeS002G024082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 0 q11EdgeS002G024082P00LogP0 q11EdgeS002G024082P00LogP1 q11EdgeS002G024082P00LogP0_exact hBridge19
theorem q11EdgeS002G024082P00LogP2_exact : (q11EdgeS002G024082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P00LogP2 := by
  have hBridge1 : q11EdgeS002G024082P00LogP2 = N3.frac (806382435005379992075648504942720321306769681) (31418618246833779931043717285585447604046208186641) := rfl
  have hBridge2 : q11EdgeS002G024082P00LogP1 = N3.frac (28396873683653628424041) (5605231328574564720865129) := rfl
  have hBridge3 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt4 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge8 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge10 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge9.trans hBridge8
  have hInt11 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31418618246833779931043717285585447604046208186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28396873683653628424041 : Int) * (28396873683653628424041 : Int) * (31418618246833779931043717285585447604046208186641 : Int) = (806382435005379992075648504942720321306769681 : Int) * 5605231328574564720865129 * 5605231328574564720865129 := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogP1 * (q11EdgeS002G024082P00LogY ^ 2)) = N3.frac (806382435005379992075648504942720321306769681) (31418618246833779931043717285585447604046208186641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31418618246833779931043717285585447604046208186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31418618246833779931043717285585447604046208186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (806382435005379992075648504942720321306769681 : Int) * 31418618246833779931043717285585447604046208186641 = (806382435005379992075648504942720321306769681 : Int) * 31418618246833779931043717285585447604046208186641 := rfl
  have hBridge19 : (q11EdgeS002G024082P00LogP1 * (q11EdgeS002G024082P00LogY ^ 2)) = q11EdgeS002G024082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 1 q11EdgeS002G024082P00LogP1 q11EdgeS002G024082P00LogP2 q11EdgeS002G024082P00LogP1_exact hBridge19
theorem q11EdgeS002G024082P00LogP3_exact : (q11EdgeS002G024082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P00LogP3 := by
  have hBridge1 : q11EdgeS002G024082P00LogP3 = N3.frac (22898740147564807540554642210742989315284280206722374143296590300921) (176108623297677169701104023304625487659017828517624937463307985947820541689) := rfl
  have hBridge2 : q11EdgeS002G024082P00LogP2 = N3.frac (806382435005379992075648504942720321306769681) (31418618246833779931043717285585447604046208186641) := rfl
  have hBridge3 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt4 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge8 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge10 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge9.trans hBridge8
  have hInt11 : (31418618246833779931043717285585447604046208186641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176108623297677169701104023304625487659017828517624937463307985947820541689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (806382435005379992075648504942720321306769681 : Int) * (28396873683653628424041 : Int) * (176108623297677169701104023304625487659017828517624937463307985947820541689 : Int) = (22898740147564807540554642210742989315284280206722374143296590300921 : Int) * 31418618246833779931043717285585447604046208186641 * 5605231328574564720865129 := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogP2 * (q11EdgeS002G024082P00LogY ^ 2)) = N3.frac (22898740147564807540554642210742989315284280206722374143296590300921) (176108623297677169701104023304625487659017828517624937463307985947820541689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176108623297677169701104023304625487659017828517624937463307985947820541689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176108623297677169701104023304625487659017828517624937463307985947820541689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22898740147564807540554642210742989315284280206722374143296590300921 : Int) * 176108623297677169701104023304625487659017828517624937463307985947820541689 = (22898740147564807540554642210742989315284280206722374143296590300921 : Int) * 176108623297677169701104023304625487659017828517624937463307985947820541689 := rfl
  have hBridge19 : (q11EdgeS002G024082P00LogP2 * (q11EdgeS002G024082P00LogY ^ 2)) = q11EdgeS002G024082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 2 q11EdgeS002G024082P00LogP2 q11EdgeS002G024082P00LogP3 q11EdgeS002G024082P00LogP2_exact hBridge19
theorem q11EdgeS002G024082P00LogP4_exact : (q11EdgeS002G024082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P00LogP4 := by
  have hBridge1 : q11EdgeS002G024082P00LogP4 = N3.frac (650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761) (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881) := rfl
  have hBridge2 : q11EdgeS002G024082P00LogP3 = N3.frac (22898740147564807540554642210742989315284280206722374143296590300921) (176108623297677169701104023304625487659017828517624937463307985947820541689) := rfl
  have hBridge3 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt4 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge8 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge10 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge9.trans hBridge8
  have hInt11 : (176108623297677169701104023304625487659017828517624937463307985947820541689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22898740147564807540554642210742989315284280206722374143296590300921 : Int) * (28396873683653628424041 : Int) * (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 : Int) = (650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761 : Int) * 176108623297677169701104023304625487659017828517624937463307985947820541689 * 5605231328574564720865129 := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogP3 * (q11EdgeS002G024082P00LogY ^ 2)) = N3.frac (650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761) (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761 : Int) * 987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 = (650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761 : Int) * 987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 := rfl
  have hBridge19 : (q11EdgeS002G024082P00LogP3 * (q11EdgeS002G024082P00LogY ^ 2)) = q11EdgeS002G024082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 3 q11EdgeS002G024082P00LogP3 q11EdgeS002G024082P00LogP4 q11EdgeS002G024082P00LogP3_exact hBridge19
theorem q11EdgeS002G024082P00LogP5_exact : (q11EdgeS002G024082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P00LogP5 := by
  have hBridge1 : q11EdgeS002G024082P00LogP5 = N3.frac (18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201) (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649) := rfl
  have hBridge2 : q11EdgeS002G024082P00LogP4 = N3.frac (650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761) (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881) := rfl
  have hBridge3 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt4 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge8 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge10 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge9.trans hBridge8
  have hInt11 : (987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (650252631485205887220513235554374737147200922571710951742479611085153513384882839180841761 : Int) * (28396873683653628424041 : Int) * (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 : Int) = (18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201 : Int) * 987129572540276543225972704438532339720846154716697477253570395573554881339680451712840649490862881 * 5605231328574564720865129 := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogP4 * (q11EdgeS002G024082P00LogY ^ 2)) = N3.frac (18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201) (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201 : Int) * 5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 = (18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201 : Int) * 5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 := rfl
  have hBridge19 : (q11EdgeS002G024082P00LogP4 * (q11EdgeS002G024082P00LogY ^ 2)) = q11EdgeS002G024082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 4 q11EdgeS002G024082P00LogP4 q11EdgeS002G024082P00LogP5 q11EdgeS002G024082P00LogP4_exact hBridge19
theorem q11EdgeS002G024082P00LogP6_exact : (q11EdgeS002G024082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P00LogP6 := by
  have hBridge1 : q11EdgeS002G024082P00LogP6 = N3.frac (524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241) (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721) := rfl
  have hBridge2 : q11EdgeS002G024082P00LogP5 = N3.frac (18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201) (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649) := rfl
  have hBridge3 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hInt4 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge8 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge10 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge9.trans hBridge8
  have hInt11 : (5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18465141838748763865395046577737563136817980143694607965073830955384488027321331230779081850375475010642229176201 : Int) * (28396873683653628424041 : Int) * (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 : Int) = (524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241 : Int) * 5533089605365176449178086486935141930162336271887223557778512059449048164344412380003726352964430088022749860033539033376649 * 5605231328574564720865129 := rfl
  have hBridge15 : (q11EdgeS002G024082P00LogP5 * (q11EdgeS002G024082P00LogY ^ 2)) = N3.frac (524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241) (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241 : Int) * 31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 = (524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241 : Int) * 31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 := rfl
  have hBridge19 : (q11EdgeS002G024082P00LogP5 * (q11EdgeS002G024082P00LogY ^ 2)) = q11EdgeS002G024082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00LogY ^ 2) 5 q11EdgeS002G024082P00LogP5 q11EdgeS002G024082P00LogP6 q11EdgeS002G024082P00LogP5_exact hBridge19
def q11EdgeS002G024082P00LogPositive : QI := ⟨((1681031343565 : Rat) / 1099511627776), ((1681031343567 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P00LogPositive_exact : logPos q11EdgeS002G024082P00LogArgument q11EdgeS002G024082P00LogK = q11EdgeS002G024082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P00LogArgument q11EdgeS002G024082P00LogK q11EdgeS002G024082P00LogDown q11EdgeS002G024082P00LogUp q11EdgeS002G024082P00LogY q11EdgeS002G024082P00LogH0 q11EdgeS002G024082P00LogP6 q11EdgeS002G024082P00LogPositive
    q11EdgeS002G024082P00LogDown_exact q11EdgeS002G024082P00LogUp_exact q11EdgeS002G024082P00LogY_exact q11EdgeS002G024082P00LogH0_exact q11EdgeS002G024082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P00LogDown = N3.frac (1268025347347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P00LogUp = N3.frac (317006336837) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G024082P00LogY = N3.frac (168513719571) (2367536975123) := rfl
  have hBridge7 : q11EdgeS002G024082P00LogH0 = N3.frac (2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828) (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865) := rfl
  have hBridge8 : q11EdgeS002G024082P00LogP6 = N3.frac (524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241) (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1268025347347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268025347346 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2367536975123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367536975122 rfl
  have hInt15 : (0 : Int) * 2367536975123 ≤ (168513719571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168513719571 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G024082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168513719571 : Int) * (2133847834832938535610479724037412423051397204171148134687397784713504943732524721947677026733135039445245692736349405207294828 : Int) * (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 : Int) = (359582635646223330023743777505221984970554764583430288257811888040938202664664805026115595417786588290750156074968815307374727769110678788 : Int) * 2367536975123 * 2130239498065592932933563297470029643112499464676581069744727142887883543272598766301434645891305583888758696112912527850009865 := rfl
  have hBridge21 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0) = N3.frac (359582635646223330023743777505221984970554764583430288257811888040938202664664805026115595417786588290750156074968815307374727769110678788) (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (359582635646223330023743777505221984970554764583430288257811888040938202664664805026115595417786588290750156074968815307374727769110678788 : Int) * (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 : Int) = (719165271292446660047487555010443969941109529166860576515623776081876405329329610052231190835573176581500312149937630614749455538221357576 : Int) * 1 * 5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) = N3.frac (719165271292446660047487555010443969941109529166860576515623776081876405329329610052231190835573176581500312149937630614749455538221357576) (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73427377001138951157303937995512934893140069645227775968987236636610737174837443468051324936977621216777300020849524762442771263100664859749491671548698456619683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168513719571 : Int) * (524352300345696343817772840034590032070951822492104044137203190736349049307048100104352183666906556140820330517439804778006409333448241 : Int) * (73427377001138951157303937995512934893140069645227775968987236636610737174837443468051324936977621216777300020849524762442771263100664859749491671548698456619683 : Int) = (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611 : Int) * 2367536975123 * 31014247199803161997809199609134891479874977662472685866501872172463539623335524926440084582427900967898787811665739185174873707441952577629386972721 := rfl
  have hBridge31 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) = N3.frac (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611) (73427377001138951157303937995512934893140069645227775968987236636610737174837443468051324936977621216777300020849524762442771263100664859749491671548698456619683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2367536975123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (168513719571 : Int) * (168513719571 : Int) * (5605231328574564720865129 : Int) = (28396873683653628424041 : Int) * 2367536975123 * 2367536975123 := rfl
  have hBridge36 : (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) = N3.frac (28396873683653628424041) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G024082P00LogY ^ 2) = (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogY) := pow_two q11EdgeS002G024082P00LogY
  have hBridge38 : (q11EdgeS002G024082P00LogY ^ 2) = N3.frac (28396873683653628424041) (5605231328574564720865129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5605231328574564720865129 - (28396873683653628424041 : Int) * 1) * (5605231328574564720865129 : Int) = (5576834454890911092441088 : Int) * 1 * 5605231328574564720865129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2)) = N3.frac (5576834454890911092441088) (5605231328574564720865129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73427377001138951157303937995512934893140069645227775968987236636610737174837443468051324936977621216777300020849524762442771263100664859749491671548698456619683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5605231328574564720865129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73055383799182448035153058295721376228497591825480933393032466794837873919643498504875282004769634843294496829592305854533580258604713651628992330578082215755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5576834454890911092441088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611 : Int) * 5605231328574564720865129 * (73055383799182448035153058295721376228497591825480933393032466794837873919643498504875282004769634843294496829592305854533580258604713651628992330578082215755776 : Int) = (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611 : Int) * 73427377001138951157303937995512934893140069645227775968987236636610737174837443468051324936977621216777300020849524762442771263100664859749491671548698456619683 * (5576834454890911092441088 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))) = N3.frac (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611) (73055383799182448035153058295721376228497591825480933393032466794837873919643498504875282004769634843294496829592305854533580258604713651628992330578082215755776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73055383799182448035153058295721376228497591825480933393032466794837873919643498504875282004769634843294496829592305854533580258604713651628992330578082215755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611 : Int) * (36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 : Int) = (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611 : Int) * 1 * 73055383799182448035153058295721376228497591825480933393032466794837873919643498504875282004769634843294496829592305854533580258604713651628992330578082215755776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2)))) = N3.frac (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611) (36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G024082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G024082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G024082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G024082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((317006336837 : Int) * 1099511627776 - (1268025347347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G024082P00LogUp - q11EdgeS002G024082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1268025347347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1268025347347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1268025347347 : Int) = (1 : Int) * 1099511627776 * (1268025347347 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G024082P00LogUp - q11EdgeS002G024082P00LogDown) / q11EdgeS002G024082P00LogDown) = N3.frac (1) (1268025347347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((719165271292446660047487555010443969941109529166860576515623776081876405329329610052231190835573176581500312149937630614749455538221357576 : Int) * 36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 - (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611 : Int) * 5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395) * (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) = (182302984713846269253381652932188044799525205378730745451472408915098130227841563745207532079321588890129805510999006390277604016619662227882454937140254131796919 : Int) * 5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 * 36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) = N3.frac (182302984713846269253381652932188044799525205378730745451472408915098130227841563745207532079321588890129805510999006390277604016619662227882454937140254131796919) (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G024082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((182302984713846269253381652932188044799525205378730745451472408915098130227841563745207532079321588890129805510999006390277604016619662227882454937140254131796919 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080) * (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 : Int) = (186408772506077476205917762358463704772892400668391392135925541700929130619659079026678860560204227935281884467982398076879184231742750069028851940724081719593289899463935191047 : Int) * 1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) + ((q11EdgeS002G024082P00LogK : Rat) * L2.lo)) = N3.frac (186408772506077476205917762358463704772892400668391392135925541700929130619659079026678860560204227935281884467982398076879184231742750069028851940724081719593289899463935191047) (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((719165271292446660047487555010443969941109529166860576515623776081876405329329610052231190835573176581500312149937630614749455538221357576 : Int) * 36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 + (88360556496863440038828171891369146604356271790485791255491665131991548691300355414793139715066577874575565162711384587233957970857333914317224611 : Int) * 5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395) * (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) = (182302984713852454492336433372990762771557601218993050390497742920486014644400803153615923104200624409909860171450226679838993813540768604940414950514256337519689 : Int) * 5043420777537751702280974256014047420003710213392349533360914793651774006767099759380560167948774262325231086718426504247503850427809588395 * 36527691899591224017576529147860688114248795912740466696516233397418936959821749252437641002384817421647248414796152927266790129302356825814496165289041107877888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) = N3.frac (182302984713852454492336433372990762771557601218993050390497742920486014644400803153615923104200624409909860171450226679838993813540768604940414950514256337519689) (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1268025347347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((182302984713852454492336433372990762771557601218993050390497742920486014644400803153615923104200624409909860171450226679838993813540768604940414950514256337519689 : Int) * 1268025347347 + (1 : Int) * 1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080) * (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) = (182302984714860690817549130273257357123620356825591292674258909929644344360921621551705119376156823980039326486387170036725018275333240302498361960425959430112329 : Int) * 1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 * 1268025347347 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) + ((q11EdgeS002G024082P00LogUp - q11EdgeS002G024082P00LogDown) / q11EdgeS002G024082P00LogDown)) = N3.frac (182302984714860690817549130273257357123620356825591292674258909929644344360921621551705119376156823980039326486387170036725018275333240302498361960425959430112329) (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G024082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((182302984714860690817549130273257357123620356825591292674258909929644344360921621551705119376156823980039326486387170036725018275333240302498361960425959430112329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080) * (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 : Int) = (186408772506174218985337128791992671486351940891247035922430660712659138439963586677465919665507301583503868935064908153970660829314057134947257695989972821060653708245581240313 : Int) * 1278469216485692840615178520175124083998707856945916334378068168909662793593761223835317435083468609757653694517865352454337654525582488903507365785116438775726080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) + ((q11EdgeS002G024082P00LogUp - q11EdgeS002G024082P00LogDown) / q11EdgeS002G024082P00LogDown)) + ((q11EdgeS002G024082P00LogK : Rat) * L2.hi)) = N3.frac (186408772506174218985337128791992671486351940891247035922430660712659138439963586677465919665507301583503868935064908153970660829314057134947257695989972821060653708245581240313) (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1681031343565 : Int) * 121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 ≤ (186408772506077476205917762358463704772892400668391392135925541700929130619659079026678860560204227935281884467982398076879184231742750069028851940724081719593289899463935191047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74944073784335561443309046365388495814679993662233168439432822417608427976922302912464498756867080674853038874620471005641003123140157264764200820784286526650771714656511721472 rfl
  have hInt114 : (186408772506077476205917762358463704772892400668391392135925541700929130619659079026678860560204227935281884467982398076879184231742750069028851940724081719593289899463935191047 : Int) * 1099511627776 < ((1681031343565 : Int)+1) * 121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46980251823507154832399964729193497669693848285886599167118173305130104432150689778128976116052823057223004685204029312346215211590228411000585497528972481349228285343488278527 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) + ((q11EdgeS002G024082P00LogK : Rat) * L2.lo))) = N3.frac (1681031343565) 1099511627776 := root129_rdn_cert (1681031343565 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1681031343567 : Int)-1) * 121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 < (186408772506174218985337128791992671486351940891247035922430660712659138439963586677465919665507301583503868935064908153970660829314057134947257695989972821060653708245581240313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59389559051454944635649930434026541078860850482777027576747163023088806674974434649575724656512126533655539877568652138691705068286615960246023168005791051749622695795661733887 rfl
  have hInt118 : (186408772506174218985337128791992671486351940891247035922430660712659138439963586677465919665507301583503868935064908153970660829314057134947257695989972821060653708245581240313 : Int) * 1099511627776 ≤ (1681031343567 : Int) * 121924325607842716275709011094581993484373841948119767606550995722738532409072992690593474872919903732076043559824500317987218334730385675764786318313259008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62534766556387771640059080660555452405512991465342740029803832699649725734098558041017750216407777198420503682255848179295513266443769715518763150307467956250377304204338266112 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) + ((q11EdgeS002G024082P00LogUp - q11EdgeS002G024082P00LogDown) / q11EdgeS002G024082P00LogDown)) + ((q11EdgeS002G024082P00LogK : Rat) * L2.hi))) = N3.frac (1681031343567) 1099511627776 := root129_rup_cert (1681031343567 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G024082P00LogPositive.lo = N3.frac (1681031343565) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G024082P00LogPositive.hi = N3.frac (1681031343567) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1681031343565 : Int) * 1099511627776 = (1681031343565 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) + ((q11EdgeS002G024082P00LogK : Rat) * L2.lo))) = q11EdgeS002G024082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1681031343567 : Int) * 1099511627776 = (1681031343567 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082P00LogY * q11EdgeS002G024082P00LogP6) / ((1 : Rat) - (q11EdgeS002G024082P00LogY ^ 2))))) + ((q11EdgeS002G024082P00LogUp - q11EdgeS002G024082P00LogDown) / q11EdgeS002G024082P00LogDown)) + ((q11EdgeS002G024082P00LogK : Rat) * L2.hi))) = q11EdgeS002G024082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G024082P00LogValue : QI := ⟨((1681031343565 : Rat) / 1099511627776), ((1681031343567 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P00LogValue_exact : logI q11EdgeS002G024082P00LogArgument = q11EdgeS002G024082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P00LogArgument q11EdgeS002G024082P00LogK q11EdgeS002G024082P00LogPositive q11EdgeS002G024082P00LogValue q11EdgeS002G024082P00LogK_exact q11EdgeS002G024082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P00LogArgument = N3.frac (11681913796365592329268202433268243978401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (11681913796365592329268202433268243978401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11681913796365592329268202433268243978400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P00LogPositive.lo = N3.frac (1681031343565) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082P00LogPositive.hi = N3.frac (1681031343567) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G024082P00LogValue.lo = N3.frac (1681031343565) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082P00LogValue.hi = N3.frac (1681031343567) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1681031343565 : Int) * 1099511627776 = (1681031343565 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082P00LogPositive.lo = q11EdgeS002G024082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1681031343567 : Int) * 1099511627776 = (1681031343567 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G024082P00LogPositive.hi = q11EdgeS002G024082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P00AtanMagnitude : Rat := ((11965655686424376439 : Rat) / 1021881585000000000)
def q11EdgeS002G024082P00AtanReduced : Rat := ((1021881585000000000 : Rat) / 11965655686424376439)
def q11EdgeS002G024082P00AtanRatio : Rat := ((1021881585000000000 : Rat) / 11965655686424376439)
def q11EdgeS002G024082P00AtanDown : Rat := ((46949816807 : Rat) / 549755813888)
def q11EdgeS002G024082P00AtanUp : Rat := ((93899633615 : Rat) / 1099511627776)
def q11EdgeS002G024082P00AtanIndex : Nat := 0
theorem q11EdgeS002G024082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P00AtanArgument = q11EdgeS002G024082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P00AtanArgument = N3.frac (11965655686424376439) (1021881585000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1021881585000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021881584999999999 rfl
  have hInt5 : (0 : Int) * 1021881585000000000 ≤ (11965655686424376439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11965655686424376439 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P00AtanMagnitude = N3.frac (11965655686424376439) (1021881585000000000) := rfl
  have hInt8 : (1021881585000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1021881585000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11965655686424376439 : Int) * 1021881585000000000 = (11965655686424376439 : Int) * 1021881585000000000 := rfl
  have hBridge11 : q11EdgeS002G024082P00AtanArgument = q11EdgeS002G024082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P00AtanMagnitude = q11EdgeS002G024082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P00AtanMagnitude = N3.frac (11965655686424376439) (1021881585000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1021881585000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021881584999999999 rfl
  have hInt5 : (1 : Int) * 1021881585000000000 < (11965655686424376439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10943774101424376438 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1021881585000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1021881585000000000 * (11965655686424376439 : Int) = (1021881585000000000 : Int) * 1 * (11965655686424376439 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P00AtanMagnitude) = N3.frac (1021881585000000000) (11965655686424376439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P00AtanReduced = N3.frac (1021881585000000000) (11965655686424376439) := rfl
  have hInt14 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1021881585000000000 : Int) * 11965655686424376439 = (1021881585000000000 : Int) * 11965655686424376439 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P00AtanMagnitude) = q11EdgeS002G024082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P00AtanIndex_exact : atIdx q11EdgeS002G024082P00AtanReduced = q11EdgeS002G024082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P00AtanReduced = N3.frac (1021881585000000000) (11965655686424376439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11965655686424376439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11965655686424376438 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1021881585000000000 : Int) * 8 < (1 : Int) * 11965655686424376439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3790603006424376438 rfl
  have hBridge13 : q11EdgeS002G024082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082P00AtanIndex]
theorem q11EdgeS002G024082P00AtanRatio_exact : (q11EdgeS002G024082P00AtanReduced - (q11EdgeS002G024082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P00AtanReduced * ((q11EdgeS002G024082P00AtanIndex : Rat) / 4)) = q11EdgeS002G024082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P00AtanReduced = N3.frac (1021881585000000000) (11965655686424376439) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1021881585000000000 : Int) * 1 - (0 : Int) * 11965655686424376439) * (11965655686424376439 : Int) = (1021881585000000000 : Int) * 11965655686424376439 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082P00AtanReduced - ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1021881585000000000) (11965655686424376439) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1021881585000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11965655686424376439 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082P00AtanReduced * ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P00AtanReduced * ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1021881585000000000 : Int) * 1 * (11965655686424376439 : Int) = (1021881585000000000 : Int) * 11965655686424376439 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P00AtanReduced - ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P00AtanReduced * ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1021881585000000000) (11965655686424376439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P00AtanRatio = N3.frac (1021881585000000000) (11965655686424376439) := rfl
  have hInt35 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11965655686424376439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1021881585000000000 : Int) * 11965655686424376439 = (1021881585000000000 : Int) * 11965655686424376439 := rfl
  have hBridge38 : ((q11EdgeS002G024082P00AtanReduced - ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P00AtanReduced * ((q11EdgeS002G024082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P00AtanDown_exact : rdn q11EdgeS002G024082P00AtanRatio = q11EdgeS002G024082P00AtanDown := by
  have hBridge1 : q11EdgeS002G024082P00AtanRatio = N3.frac (1021881585000000000) (11965655686424376439) := rfl
  have hInt2 : 0 < (11965655686424376439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93899633614 : Int) * 11965655686424376439 ≤ (1021881585000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11144283619485979454 rfl
  have hInt4 : (1021881585000000000 : Int) * 1099511627776 < ((93899633614 : Int)+1) * 11965655686424376439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821372066938396984 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P00AtanRatio) = N3.frac (93899633614) 1099511627776 := root129_rdn_cert (93899633614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93899633614 : Int) * 549755813888 = (46949816807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P00AtanRatio) = q11EdgeS002G024082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P00AtanUp_exact : rup q11EdgeS002G024082P00AtanRatio = q11EdgeS002G024082P00AtanUp := by
  have hBridge1 : q11EdgeS002G024082P00AtanRatio = N3.frac (1021881585000000000) (11965655686424376439) := rfl
  have hInt2 : 0 < (11965655686424376439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93899633615 : Int)-1) * 11965655686424376439 < (1021881585000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11144283619485979453 rfl
  have hInt4 : (1021881585000000000 : Int) * 1099511627776 ≤ (93899633615 : Int) * 11965655686424376439 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 821372066938396985 rfl
  have hBridge5 : (rup q11EdgeS002G024082P00AtanRatio) = N3.frac (93899633615) 1099511627776 := root129_rup_cert (93899633615 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P00AtanUp = N3.frac (93899633615) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93899633615 : Int) * 1099511627776 = (93899633615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P00AtanRatio) = q11EdgeS002G024082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P00AtanH0 : Rat := ((8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G024082P00AtanH1 : Rat := ((9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G024082P00AtanH2 : Rat := ((19032535657926256092683652622381778923520724777883687931847147996402442837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G024082P00AtanH3 : Rat := ((8992049754868566258506021044141767693027078187615 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G024082P00AtanH4 : Rat := ((3304707436256332493364743 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G024082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P00AtanP1 : Rat := ((2204285298210859675249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G024082P00AtanP2 : Rat := ((4858873675908538568229312181050113743212001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G024082P00AtanP3 : Rat := ((10710343809668948883991832050864104120848827977149492309019463249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G024082P00AtanP4 : Rat := ((23608653398436953889608634969682631590542041435315212362419683176627080376304430424001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G024082P00AtanP5 : Rat := ((52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G024082P00AtanP6 : Rat := ((114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G024082P00AtanH6_exact : hsum (-q11EdgeS002G024082P00AtanDown ^ 2) 6 0 = q11EdgeS002G024082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge8 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (-2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P00AtanH5_exact : hsum (-q11EdgeS002G024082P00AtanDown ^ 2) 5 1 = q11EdgeS002G024082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge8 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (-2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2204285298210859675249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH6)) = q11EdgeS002G024082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P00AtanDown ^ 2) 5 0 q11EdgeS002G024082P00AtanH6 q11EdgeS002G024082P00AtanH5 q11EdgeS002G024082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_40020cba3f90952d : q11EdgeS002G024082P00AtanH4 = N3.frac (3304707436256332493364743) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanH4_exact : hsum (-q11EdgeS002G024082P00AtanDown ^ 2) 4 2 = q11EdgeS002G024082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge8 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (-2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P00AtanH4 = N3.frac (3304707436256332493364743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40020cba3f90952d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2204285298210859675249 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2204285298210859675249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH5) = N3.frac (-2204285298210859675249) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2204285298210859675249 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304707436256332493364743 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH5)) = N3.frac (3304707436256332493364743) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304707436256332493364743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304707436256332493364743 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH5)) = q11EdgeS002G024082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P00AtanDown ^ 2) 4 1 q11EdgeS002G024082P00AtanH5 q11EdgeS002G024082P00AtanH4 q11EdgeS002G024082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1ca5e36ece2ccc9b : q11EdgeS002G024082P00AtanH3 = N3.frac (8992049754868566258506021044141767693027078187615) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanH3_exact : hsum (-q11EdgeS002G024082P00AtanDown ^ 2) 3 3 = q11EdgeS002G024082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge8 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (-2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P00AtanH3 = N3.frac (8992049754868566258506021044141767693027078187615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ca5e36ece2ccc9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P00AtanH4 = N3.frac (3304707436256332493364743) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40020cba3f90952d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2204285298210859675249 : Int) * (3304707436256332493364743 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7284518016627935411325551184319070156286346007 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH4) = N3.frac (-7284518016627935411325551184319070156286346007) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7284518016627935411325551184319070156286346007 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8992049754868566258506021044141767693027078187615 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH4)) = N3.frac (8992049754868566258506021044141767693027078187615) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8992049754868566258506021044141767693027078187615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8992049754868566258506021044141767693027078187615 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH4)) = q11EdgeS002G024082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P00AtanDown ^ 2) 3 2 q11EdgeS002G024082P00AtanH4 q11EdgeS002G024082P00AtanH3 q11EdgeS002G024082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6377903339f0b1ed : q11EdgeS002G024082P00AtanH2 = N3.frac (19032535657926256092683652622381778923520724777883687931847147996402442837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanH2_exact : hsum (-q11EdgeS002G024082P00AtanDown ^ 2) 2 4 = q11EdgeS002G024082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge8 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (-2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P00AtanH2 = N3.frac (19032535657926256092683652622381778923520724777883687931847147996402442837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6377903339f0b1ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P00AtanH3 = N3.frac (8992049754868566258506021044141767693027078187615) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ca5e36ece2ccc9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2204285298210859675249 : Int) * (8992049754868566258506021044141767693027078187615 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-19821043075437345217098125570027126134749858594524719812673830393841135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH3) = N3.frac (-19821043075437345217098125570027126134749858594524719812673830393841135) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-19821043075437345217098125570027126134749858594524719812673830393841135 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19032535657926256092683652622381778923520724777883687931847147996402442837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH3)) = N3.frac (19032535657926256092683652622381778923520724777883687931847147996402442837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19032535657926256092683652622381778923520724777883687931847147996402442837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19032535657926256092683652622381778923520724777883687931847147996402442837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH3)) = q11EdgeS002G024082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P00AtanDown ^ 2) 2 3 q11EdgeS002G024082P00AtanH3 q11EdgeS002G024082P00AtanH2 q11EdgeS002G024082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e468abbbc579725 : q11EdgeS002G024082P00AtanH1 = N3.frac (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanH1_exact : hsum (-q11EdgeS002G024082P00AtanDown ^ 2) 1 5 = q11EdgeS002G024082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge8 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (-2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P00AtanH1 = N3.frac (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e468abbbc579725
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P00AtanH2 = N3.frac (19032535657926256092683652622381778923520724777883687931847147996402442837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6377903339f0b1ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2204285298210859675249 : Int) * (19032535657926256092683652622381778923520724777883687931847147996402442837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-41953138538440797761280843752948983661049549158901821696576356406503811708112770542920106241413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH2) = N3.frac (-41953138538440797761280843752948983661049549158901821696576356406503811708112770542920106241413) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-41953138538440797761280843752948983661049549158901821696576356406503811708112770542920106241413 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH2)) = N3.frac (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH2)) = q11EdgeS002G024082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P00AtanDown ^ 2) 1 4 q11EdgeS002G024082P00AtanH2 q11EdgeS002G024082P00AtanH1 q11EdgeS002G024082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3f6ddb7e678ed66 : q11EdgeS002G024082P00AtanH0 = N3.frac (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanH0_exact : hsum (-q11EdgeS002G024082P00AtanDown ^ 2) 0 6 = q11EdgeS002G024082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge8 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (-2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P00AtanH0 = N3.frac (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3f6ddb7e678ed66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P00AtanH1 = N3.frac (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0e468abbbc579725
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2204285298210859675249 : Int) * (9595019621182852738044383494629209970894121245067402667712927772635151591716261586005990871929467 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-21150160687018094381500679138276458671222850325263697867383730043385415579318294975146344575493881919299671761653662283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH1) = N3.frac (-21150160687018094381500679138276458671222850325263697867383730043385415579318294975146344575493881919299671761653662283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-21150160687018094381500679138276458671222850325263697867383730043385415579318294975146344575493881919299671761653662283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH1)) = N3.frac (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P00AtanDown ^ 2)) * q11EdgeS002G024082P00AtanH1)) = q11EdgeS002G024082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P00AtanDown ^ 2) 0 5 q11EdgeS002G024082P00AtanH1 q11EdgeS002G024082P00AtanH0 q11EdgeS002G024082P00AtanH1_exact hBridge33
theorem q11EdgeS002G024082P00AtanP0_exact : (q11EdgeS002G024082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca476089980a7a4e : q11EdgeS002G024082P00AtanP1 = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanP1_exact : (q11EdgeS002G024082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P00AtanP1 = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca476089980a7a4e
  have hBridge2 : q11EdgeS002G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge10 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2204285298210859675249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00AtanP0 * (q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2204285298210859675249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2204285298210859675249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P00AtanP0 * (q11EdgeS002G024082P00AtanDown ^ 2)) = q11EdgeS002G024082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00AtanDown ^ 2) 0 q11EdgeS002G024082P00AtanP0 q11EdgeS002G024082P00AtanP1 q11EdgeS002G024082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0006305e7e5a9b3c : q11EdgeS002G024082P00AtanP2 = N3.frac (4858873675908538568229312181050113743212001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanP2_exact : (q11EdgeS002G024082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P00AtanP2 = N3.frac (4858873675908538568229312181050113743212001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0006305e7e5a9b3c
  have hBridge2 : q11EdgeS002G024082P00AtanP1 = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca476089980a7a4e
  have hBridge3 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge10 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2204285298210859675249 : Int) * (2204285298210859675249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4858873675908538568229312181050113743212001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00AtanP1 * (q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (4858873675908538568229312181050113743212001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4858873675908538568229312181050113743212001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4858873675908538568229312181050113743212001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P00AtanP1 * (q11EdgeS002G024082P00AtanDown ^ 2)) = q11EdgeS002G024082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00AtanDown ^ 2) 1 q11EdgeS002G024082P00AtanP1 q11EdgeS002G024082P00AtanP2 q11EdgeS002G024082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38954339f93acf52 : q11EdgeS002G024082P00AtanP3 = N3.frac (10710343809668948883991832050864104120848827977149492309019463249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanP3_exact : (q11EdgeS002G024082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P00AtanP3 = N3.frac (10710343809668948883991832050864104120848827977149492309019463249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38954339f93acf52
  have hBridge2 : q11EdgeS002G024082P00AtanP2 = N3.frac (4858873675908538568229312181050113743212001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0006305e7e5a9b3c
  have hBridge3 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge10 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4858873675908538568229312181050113743212001 : Int) * (2204285298210859675249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10710343809668948883991832050864104120848827977149492309019463249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00AtanP2 * (q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (10710343809668948883991832050864104120848827977149492309019463249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10710343809668948883991832050864104120848827977149492309019463249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10710343809668948883991832050864104120848827977149492309019463249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P00AtanP2 * (q11EdgeS002G024082P00AtanDown ^ 2)) = q11EdgeS002G024082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00AtanDown ^ 2) 2 q11EdgeS002G024082P00AtanP2 q11EdgeS002G024082P00AtanP3 q11EdgeS002G024082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0da6a9286a74d5df : q11EdgeS002G024082P00AtanP4 = N3.frac (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanP4_exact : (q11EdgeS002G024082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P00AtanP4 = N3.frac (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0da6a9286a74d5df
  have hBridge2 : q11EdgeS002G024082P00AtanP3 = N3.frac (10710343809668948883991832050864104120848827977149492309019463249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_38954339f93acf52
  have hBridge3 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge10 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10710343809668948883991832050864104120848827977149492309019463249 : Int) * (2204285298210859675249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00AtanP3 * (q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P00AtanP3 * (q11EdgeS002G024082P00AtanDown ^ 2)) = q11EdgeS002G024082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00AtanDown ^ 2) 3 q11EdgeS002G024082P00AtanP3 q11EdgeS002G024082P00AtanP4 q11EdgeS002G024082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_22f53ab451388bdc : q11EdgeS002G024082P00AtanP5 = N3.frac (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanP5_exact : (q11EdgeS002G024082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P00AtanP5 = N3.frac (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22f53ab451388bdc
  have hBridge2 : q11EdgeS002G024082P00AtanP4 = N3.frac (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0da6a9286a74d5df
  have hBridge3 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge10 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23608653398436953889608634969682631590542041435315212362419683176627080376304430424001 : Int) * (2204285298210859675249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00AtanP4 * (q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P00AtanP4 * (q11EdgeS002G024082P00AtanDown ^ 2)) = q11EdgeS002G024082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00AtanDown ^ 2) 4 q11EdgeS002G024082P00AtanP4 q11EdgeS002G024082P00AtanP5 q11EdgeS002G024082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_19c055443df43f00 : q11EdgeS002G024082P00AtanP6 = N3.frac (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanP6_exact : (q11EdgeS002G024082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P00AtanP6 = N3.frac (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_19c055443df43f00
  have hBridge2 : q11EdgeS002G024082P00AtanP5 = N3.frac (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22f53ab451388bdc
  have hBridge3 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46949816807 : Int) * (46949816807 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2204285298210859675249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P00AtanDown ^ 2) = (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanDown) := pow_two q11EdgeS002G024082P00AtanDown
  have hBridge10 : (q11EdgeS002G024082P00AtanDown ^ 2) = N3.frac (2204285298210859675249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52040207596730426627428845338883764706395642444549543803161622850746294988621218431215883551262766235251249 : Int) * (2204285298210859675249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P00AtanP5 * (q11EdgeS002G024082P00AtanDown ^ 2)) = N3.frac (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P00AtanP5 * (q11EdgeS002G024082P00AtanDown ^ 2)) = q11EdgeS002G024082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P00AtanDown ^ 2) 5 q11EdgeS002G024082P00AtanP5 q11EdgeS002G024082P00AtanP6 q11EdgeS002G024082P00AtanP5_exact hBridge19
def q11EdgeS002G024082P00AtanSeries : QI := ⟨((1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Rat) / (45045 * 2 ^ 507)), ((1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G024082P00AtanShifted : QI := ⟨((1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Rat) / (45045 * 2 ^ 507)), ((1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G024082P00AtanPositive : QI := ⟨((534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G024082P00AtanValue : QI := ⟨((1633436480309 : Rat) / 1099511627776), ((1633436480311 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b21b5ae90c11d813 : q11EdgeS002G024082P00AtanSeries.lo = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f015cdf3f4143e13 : q11EdgeS002G024082P00AtanSeries.hi = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanSeries_exact : atser q11EdgeS002G024082P00AtanRatio = q11EdgeS002G024082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P00AtanRatio q11EdgeS002G024082P00AtanDown q11EdgeS002G024082P00AtanUp q11EdgeS002G024082P00AtanH0 q11EdgeS002G024082P00AtanP6 q11EdgeS002G024082P00AtanSeries
    q11EdgeS002G024082P00AtanDown_exact q11EdgeS002G024082P00AtanUp_exact q11EdgeS002G024082P00AtanH0_exact q11EdgeS002G024082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P00AtanDown = N3.frac (46949816807) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082P00AtanUp = N3.frac (93899633615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P00AtanH0 = N3.frac (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3f6ddb7e678ed66
  have hBridge7 : q11EdgeS002G024082P00AtanP6 = N3.frac (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_19c055443df43f00
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (46949816807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46949816807 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46949816807 : Int) * (8716638733425421615733499253469571338743260130293153755216829815282145844467903130212081340107785010585978151368785853877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (409244591707124052455425738883467633502813804723210520013714280390792396415624366354879085976243567881552229929669012137538220710739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanH0) = N3.frac (409244591707124052455425738883467633502813804723210520013714280390792396415624366354879085976243567881552229929669012137538220710739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46949816807 : Int) * (114711464521313973557846247834474178917211279189934452637082608464146666545157010437366422644805419397005005239067682700061636001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5385682244938371005470123353300883159334811177281553909648846522317393621874837233086140490706550870850189400436302942241896937855666068807 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanP6) = N3.frac (5385682244938371005470123353300883159334811177281553909648846522317393621874837233086140490706550870850189400436302942241896937855666068807) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5385682244938371005470123353300883159334811177281553909648846522317393621874837233086140490706550870850189400436302942241896937855666068807 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5385682244938371005470123353300883159334811177281553909648846522317393621874837233086140490706550870850189400436302942241896937855666068807 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanP6) / (13 : Rat)) = N3.frac (5385682244938371005470123353300883159334811177281553909648846522317393621874837233086140490706550870850189400436302942241896937855666068807) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((409244591707124052455425738883467633502813804723210520013714280390792396415624366354879085976243567881552229929669012137538220710739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5385682244938371005470123353300883159334811177281553909648846522317393621874837233086140490706550870850189400436302942241896937855666068807 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanH0) - ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanP6) / (13 : Rat))) = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((409244591707124052455425738883467633502813804723210520013714280390792396415624366354879085976243567881552229929669012137538220710739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5385682244938371005470123353300883159334811177281553909648846522317393621874837233086140490706550870850189400436302942241896937855666068807 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607925648720283622824346658145145123621563886374923119171212891660120695696182648439574511239429267532084226812208373136003201943918182839528453789620094463 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanH0) + ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanP6) / (13 : Rat))) = N3.frac (1607925648720283622824346658145145123621563886374923119171212891660120695696182648439574511239429267532084226812208373136003201943918182839528453789620094463) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((93899633615 : Int) * 549755813888 - (46949816807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G024082P00AtanUp - q11EdgeS002G024082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1607925648720283622824346658145145123621563886374923119171212891660120695696182648439574511239429267532084226812208373136003201943918182839528453789620094463 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanH0) + ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P00AtanUp - q11EdgeS002G024082P00AtanDown)) = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082P00AtanSeries.lo = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b21b5ae90c11d813
  have hBridge52 : q11EdgeS002G024082P00AtanSeries.hi = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f015cdf3f4143e13
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanH0) - ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanP6) / (13 : Rat))) = q11EdgeS002G024082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanH0) + ((q11EdgeS002G024082P00AtanDown * q11EdgeS002G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P00AtanUp - q11EdgeS002G024082P00AtanDown)) = q11EdgeS002G024082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_790c4a31579645fc : q11EdgeS002G024082P00AtanShifted.lo = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b77548c8eb7612f3 : q11EdgeS002G024082P00AtanShifted.hi = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanShifted_exact : atanS q11EdgeS002G024082P00AtanReduced = q11EdgeS002G024082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P00AtanReduced q11EdgeS002G024082P00AtanRatio q11EdgeS002G024082P00AtanIndex q11EdgeS002G024082P00AtanSeries q11EdgeS002G024082P00AtanShifted
    q11EdgeS002G024082P00AtanIndex_exact q11EdgeS002G024082P00AtanRatio_exact q11EdgeS002G024082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P00AtanSeries.lo = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b21b5ae90c11d813
  have hBridge5 : q11EdgeS002G024082P00AtanSeries.hi = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f015cdf3f4143e13
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082P00AtanSeries.lo) = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082P00AtanSeries.hi) = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082P00AtanShifted.lo = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_790c4a31579645fc
  have hBridge17 : q11EdgeS002G024082P00AtanShifted.hi = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b77548c8eb7612f3
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082P00AtanSeries.lo) = q11EdgeS002G024082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082P00AtanSeries.hi) = q11EdgeS002G024082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3868e0224d8f11cf : q11EdgeS002G024082P00AtanPositive.lo = N3.frac (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1959f2fa56655bb : q11EdgeS002G024082P00AtanPositive.hi = N3.frac (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P00AtanPositive_exact : atanP q11EdgeS002G024082P00AtanMagnitude = q11EdgeS002G024082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P00AtanMagnitude q11EdgeS002G024082P00AtanReduced q11EdgeS002G024082P00AtanShifted q11EdgeS002G024082P00AtanPositive
    q11EdgeS002G024082P00AtanReduced_exact q11EdgeS002G024082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P00AtanMagnitude = N3.frac (11965655686424376439) (1021881585000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1021881585000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021881584999999999 rfl
  have hInt7 : (1 : Int) * 1021881585000000000 < (11965655686424376439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10943774101424376438 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P00AtanShifted.lo = N3.frac (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_790c4a31579645fc
  have hBridge24 : q11EdgeS002G024082P00AtanShifted.hi = N3.frac (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b77548c8eb7612f3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1607925648737449048050052696971144152822739811209206029734731400631122981492853164793961271781216277836343869859192553325500731402942286118883134064476276223 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P00AtanShifted.hi) = N3.frac (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1607925648720246300046389235234077215666725511254628928929754330491526829189782988901774918617403980578483630414673381323458178364528446493749114023763261953 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P00AtanShifted.lo) = N3.frac (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P00AtanPositive.lo = N3.frac (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3868e0224d8f11cf
  have hBridge46 : q11EdgeS002G024082P00AtanPositive.hi = N3.frac (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1959f2fa56655bb
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P00AtanShifted.hi) = q11EdgeS002G024082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P00AtanShifted.lo) = q11EdgeS002G024082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P00AtanValue_exact : atanI q11EdgeS002G024082P00AtanArgument = q11EdgeS002G024082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P00AtanArgument q11EdgeS002G024082P00AtanMagnitude q11EdgeS002G024082P00AtanPositive q11EdgeS002G024082P00AtanValue
    q11EdgeS002G024082P00AtanMagnitude_exact q11EdgeS002G024082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P00AtanArgument = N3.frac (11965655686424376439) (1021881585000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1021881585000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021881584999999999 rfl
  have hInt7 : (0 : Int) * 1021881585000000000 ≤ (11965655686424376439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11965655686424376439 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P00AtanPositive.lo = N3.frac (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3868e0224d8f11cf
  have hBridge10 : q11EdgeS002G024082P00AtanPositive.hi = N3.frac (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1959f2fa56655bb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1633436480309 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 155043556522604000483241137598106945228654862234076772882431837479794356992413537378825736354452974733785630668919999278638966926987993399655419151084625742201263275114496 rfl
  have hInt13 : (534794459604110470243746703084880177918375667393181990897400474119373836056968020449544035745137015000659989689217746878043988502226158065838045007098214192975248284476221 : Int) * 1099511627776 < ((1633436480309 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 204941501906794706876974023274937985952005882306962908373122019150797310143935499058471385981534214618904043858731229721874195478064271078096493752390574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P00AtanPositive.lo) = N3.frac (1633436480309) 1099511627776 := root129_rdn_cert (1633436480309 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1633436480311 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 155826273886032442054893204143861243396983566586800781408534710659596026704250323298824950161935427783628072910839011192709644099032156562579611082639167210190240871350271 rfl
  have hInt17 : (534794459604438586624400683051882726744559950517847834694023707921340740859407253964039049461903436873098021005634758096452840794817070758866390925490834948919610876337347 : Int) * 1099511627776 ≤ (1633436480311 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204158784543366265305321956729183687783677177954238899847019145970995640432098713138472172174051761569061601616812217807803518306020107915172301820836032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G024082P00AtanPositive.hi) = N3.frac (1633436480311) 1099511627776 := root129_rup_cert (1633436480311 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P00AtanValue.lo = N3.frac (1633436480309) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082P00AtanValue.hi = N3.frac (1633436480311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633436480309 : Int) * 1099511627776 = (1633436480309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P00AtanPositive.lo) = q11EdgeS002G024082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633436480311 : Int) * 1099511627776 = (1633436480311 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P00AtanPositive.hi) = q11EdgeS002G024082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P00 : EV := ⟨⟨((-255728114363 : Rat) / 1099511627776), ((-255728114359 : Rat) / 1099511627776)⟩, ⟨((1681031343565 : Rat) / 2199023255552), ((1681031343567 : Rat) / 2199023255552)⟩, ⟨((1633436480309 : Rat) / 1099511627776), ((1633436480311 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082P00AtU_exact : edge q11EdgeS002G024082P00U q11EdgeS002G024082Y = q11EdgeS002G024082P00 := by
  refine q11Edge082_exact q11EdgeS002G024082P00U q11EdgeS002G024082Y q11EdgeS002G024082P00LogArgument q11EdgeS002G024082P00AtanArgument q11EdgeS002G024082P00LogValue q11EdgeS002G024082P00AtanValue q11EdgeS002G024082P00
    q11EdgeS002G024082P00LogArgument_exact q11EdgeS002G024082P00AtanArgument_exact q11EdgeS002G024082P00LogValue_exact q11EdgeS002G024082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P00U = N3.frac (107690901177819387951) (50322585762570245000) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (50322585762570245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322585762570244999 rfl
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (107690901177819387951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107690901177819387951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P00LogValue.lo = N3.frac (1681031343565) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082P00LogValue.hi = N3.frac (1681031343567) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1681031343565 : Int) * (2199023255552 : Int) = (1681031343565 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.lo) = N3.frac (1681031343565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1681031343567 : Int) * (2199023255552 : Int) = (1681031343567 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.hi) = N3.frac (1681031343567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P00AtanValue.lo = N3.frac (1633436480309) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082P00AtanValue.hi = N3.frac (1633436480311) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1681031343565 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-517991911987 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.lo) - (1 : Rat)) = N3.frac (-517991911987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (107690901177819387951 : Int) * (-517991911987 : Int) * (110660536371401944666986250240000 : Int) = (-55783015804701735040096600268637 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.lo) - (1 : Rat))) = N3.frac (-55783015804701735040096600268637) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1633436480309 : Int) * (172907088080315538542166016 : Int) = (46945649798296374649640625 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.lo) = N3.frac (46945649798296374649640625) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-55783015804701735040096600268637 : Int) * 172907088080315538542166016 + (46945649798296374649640625 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (-25737799933792055264326600268637 : Int) * 110660536371401944666986250240000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.lo)) = N3.frac (-25737799933792055264326600268637) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1681031343567 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-517991911985 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.hi) - (1 : Rat)) = N3.frac (-517991911985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22132107274280388933397250048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (107690901177819387951 : Int) * (-517991911985 : Int) * (22132107274280388933397250048000 : Int) = (-11156603160897270647548192298547 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.hi) - (1 : Rat))) = N3.frac (-11156603160897270647548192298547) (22132107274280388933397250048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1633436480311 : Int) * (172907088080315538542166016 : Int) = (46945649798353855488796875 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.hi) = N3.frac (46945649798353855488796875) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22132107274280388933397250048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22132107274280388933397250048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-11156603160897270647548192298547 : Int) * 172907088080315538542166016 + (46945649798353855488796875 : Int) * 22132107274280388933397250048000) * (22132107274280388933397250048000 : Int) = (-5147559986707977144982192298547 : Int) * 22132107274280388933397250048000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.hi)) = N3.frac (-5147559986707977144982192298547) (22132107274280388933397250048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-255728114363 : Int) * 110660536371401944666986250240000 ≤ (-25737799933792055264326600268637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80069836463367546058109446258688 rfl
  have hInt80 : (-25737799933792055264326600268637 : Int) * 1099511627776 < ((-255728114363 : Int)+1) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30590699908034398608876803981311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.lo))) = N3.frac (-255728114363) 1099511627776 := root129_rdn_cert (-255728114363 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22132107274280388933397250048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-255728114359 : Int)-1) * 22132107274280388933397250048000 < (-5147559986707977144982192298547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5070313621514978875996559638527 rfl
  have hInt84 : (-5147559986707977144982192298547 : Int) * 1099511627776 ≤ (-255728114359 : Int) * 22132107274280388933397250048000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17061793652765410057400690409472 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.hi))) = N3.frac (-255728114359) 1099511627776 := root129_rup_cert (-255728114359 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P00.g.lo = N3.frac (-255728114363) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-255728114363 : Int) * 1099511627776 = (-255728114363 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.lo))) = q11EdgeS002G024082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P00.g.hi = N3.frac (-255728114359) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-255728114359 : Int) * 1099511627776 = (-255728114359 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P00AtanValue.hi))) = q11EdgeS002G024082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P00.l.lo = N3.frac (1681031343565) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1681031343565 : Int) * 2199023255552 = (1681031343565 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.lo) = q11EdgeS002G024082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P00.l.hi = N3.frac (1681031343567) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1681031343567 : Int) * 2199023255552 = (1681031343567 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P00LogValue.hi) = q11EdgeS002G024082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P00.a.lo = N3.frac (1633436480309) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1633436480309 : Int) * 1099511627776 = (1633436480309 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082P00AtanValue.lo = q11EdgeS002G024082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P00.a.hi = N3.frac (1633436480311) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1633436480311 : Int) * 1099511627776 = (1633436480311 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082P00AtanValue.hi = q11EdgeS002G024082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P00_exact : edge (q11EdgeS002G024082X - pinnedEdge 0) q11EdgeS002G024082Y = q11EdgeS002G024082P00 := by
  rw [q11EdgeS002G024082P00U_exact]
  exact q11EdgeS002G024082P00AtU_exact

end Li2Lean.P0.Q11Data
end
