/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G031.Coordinates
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
def q11EdgeS003G031082P03U : Rat := ((547407324591966312399 : Rat) / 324471330505719411250)
def q11EdgeS003G031082P03LogArgument : Rat := ((319273170987260355204932398067270461135201 : Rat) / 105281644320151800205961047915046626562500)
def q11EdgeS003G031082P03AtanArgument : Rat := ((547407324591966312399 : Rat) / 140065670206250000000)
theorem q11EdgeS003G031082P03U_exact : q11EdgeS003G031082X - pinnedEdge 3 = q11EdgeS003G031082P03U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (20 : Int) * 1297885322022877645000) * (324471330505719411250 : Int) = (547407324591966312399 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 3) = N3.frac (547407324591966312399) (324471330505719411250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P03U = N3.frac (547407324591966312399) (324471330505719411250) := rfl
  have hInt9 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (547407324591966312399 : Int) * 324471330505719411250 = (547407324591966312399 : Int) * 324471330505719411250 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 3) = q11EdgeS003G031082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P03LogArgument_exact : q11EdgeS003G031082P03U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P03LogArgument := by
  have hBridge1 : q11EdgeS003G031082P03U = N3.frac (547407324591966312399) (324471330505719411250) := rfl
  have hInt2 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (547407324591966312399 : Int) * (547407324591966312399 : Int) * (105281644320151800205961047915046626562500 : Int) = (299654779016934366287393335567270461135201 : Int) * 324471330505719411250 * 324471330505719411250 := rfl
  have hBridge6 : (q11EdgeS003G031082P03U * q11EdgeS003G031082P03U) = N3.frac (299654779016934366287393335567270461135201) (105281644320151800205961047915046626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03U ^ 2) = (q11EdgeS003G031082P03U * q11EdgeS003G031082P03U) := pow_two q11EdgeS003G031082P03U
  have hBridge8 : (q11EdgeS003G031082P03U ^ 2) = N3.frac (299654779016934366287393335567270461135201) (105281644320151800205961047915046626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((299654779016934366287393335567270461135201 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 105281644320151800205961047915046626562500) * (105281644320151800205961047915046626562500 : Int) = (319273170987260355204932398067270461135201 : Int) * 105281644320151800205961047915046626562500 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P03U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (319273170987260355204932398067270461135201) (105281644320151800205961047915046626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P03LogArgument = N3.frac (319273170987260355204932398067270461135201) (105281644320151800205961047915046626562500) := rfl
  have hInt23 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319273170987260355204932398067270461135201 : Int) * 105281644320151800205961047915046626562500 = (319273170987260355204932398067270461135201 : Int) * 105281644320151800205961047915046626562500 := rfl
  have hBridge26 : ((q11EdgeS003G031082P03U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P03AtanArgument_exact : q11EdgeS003G031082P03U / q11EdgeS003G031082Y = q11EdgeS003G031082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P03U = N3.frac (547407324591966312399) (324471330505719411250) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140065670206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (547407324591966312399 : Int) * 259577064404575529 * (140065670206250000000 : Int) = (547407324591966312399 : Int) * 324471330505719411250 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P03U / q11EdgeS003G031082Y) = N3.frac (547407324591966312399) (140065670206250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P03AtanArgument = N3.frac (547407324591966312399) (140065670206250000000) := rfl
  have hInt10 : (140065670206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (140065670206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (547407324591966312399 : Int) * 140065670206250000000 = (547407324591966312399 : Int) * 140065670206250000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P03U / q11EdgeS003G031082Y) = q11EdgeS003G031082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P03LogK : Int := 2
def q11EdgeS003G031082P03LogDown : Rat := ((833584444383 : Rat) / 1099511627776)
def q11EdgeS003G031082P03LogUp : Rat := ((26049513887 : Rat) / 34359738368)
def q11EdgeS003G031082P03LogY : Rat := ((-265927183393 : Rat) / 1933096072159)
theorem q11EdgeS003G031082P03LogK_exact : logRed q11EdgeS003G031082P03LogArgument = q11EdgeS003G031082P03LogK := by
  have hBridge1 : q11EdgeS003G031082P03LogArgument = N3.frac (319273170987260355204932398067270461135201) (105281644320151800205961047915046626562500) := rfl
  have hInt2 : (105281644320151800205961047915046626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4505970613736430945392647264028023967301 : Int) * 319273170987260355204932398067270461135201 + (-13664637701214882642560496838621472165465 : Int) * 105281644320151800205961047915046626562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P03LogArgument.num = (319273170987260355204932398067270461135201 : Int) ∧ q11EdgeS003G031082P03LogArgument.den = (105281644320151800205961047915046626562500 : Nat) := N3.canonical hInt2 (4505970613736430945392647264028023967301) (-13664637701214882642560496838621472165465) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 319273170987260355204932398067270461135201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (319273170987260355204932398067270461135201 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 319273170987260355204932398067270461135201 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 105281644320151800205961047915046626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (105281644320151800205961047915046626562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 105281644320151800205961047915046626562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210563288640303600411922095830093253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319273170987260355204932398067270461135201 : Int) * 1 * (210563288640303600411922095830093253125000 : Int) = (319273170987260355204932398067270461135201 : Int) * 105281644320151800205961047915046626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P03LogArgument / pow2z (1 : Int)) = N3.frac (319273170987260355204932398067270461135201) (210563288640303600411922095830093253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (210563288640303600411922095830093253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210563288640303600411922095830093253124999 rfl
  have hInt41 : (4 : Int) * 210563288640303600411922095830093253125000 < (319273170987260355204932398067270461135201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115566358400566663967108810881438370905602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G031082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 319273170987260355204932398067270461135201 : Int) - (Nat.log2 105281644320151800205961047915046626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G031082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G031082P03LogDown_exact : rdn (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK) = q11EdgeS003G031082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogArgument = N3.frac (319273170987260355204932398067270461135201) (105281644320151800205961047915046626562500) := rfl
  have hInt10 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319273170987260355204932398067270461135201 : Int) * 1 * (421126577280607200823844191660186506250000 : Int) = (319273170987260355204932398067270461135201 : Int) * 105281644320151800205961047915046626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK) = N3.frac (319273170987260355204932398067270461135201) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (421126577280607200823844191660186506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (833584444383 : Int) * 421126577280607200823844191660186506250000 ≤ (319273170987260355204932398067270461135201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38345530474114699765409917446789429192976 rfl
  have hInt18 : (319273170987260355204932398067270461135201 : Int) * 1099511627776 < ((833584444383 : Int)+1) * 421126577280607200823844191660186506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382781046806492501058434274213397077057023 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK)) = N3.frac (833584444383) 1099511627776 := root129_rdn_cert (833584444383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P03LogDown = N3.frac (833584444383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833584444383 : Int) * 1099511627776 = (833584444383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK)) = q11EdgeS003G031082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P03LogUp_exact : rup (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK) = q11EdgeS003G031082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogArgument = N3.frac (319273170987260355204932398067270461135201) (105281644320151800205961047915046626562500) := rfl
  have hInt10 : (105281644320151800205961047915046626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319273170987260355204932398067270461135201 : Int) * 1 * (421126577280607200823844191660186506250000 : Int) = (319273170987260355204932398067270461135201 : Int) * 105281644320151800205961047915046626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK) = N3.frac (319273170987260355204932398067270461135201) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (421126577280607200823844191660186506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((833584444384 : Int)-1) * 421126577280607200823844191660186506250000 < (319273170987260355204932398067270461135201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38345530474114699765409917446789429192975 rfl
  have hInt18 : (319273170987260355204932398067270461135201 : Int) * 1099511627776 ≤ (833584444384 : Int) * 421126577280607200823844191660186506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382781046806492501058434274213397077057024 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK)) = N3.frac (833584444384) 1099511627776 := root129_rup_cert (833584444384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P03LogUp = N3.frac (26049513887) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833584444384 : Int) * 34359738368 = (26049513887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P03LogArgument / pow2z q11EdgeS003G031082P03LogK)) = q11EdgeS003G031082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P03LogY_exact : logCoordinate q11EdgeS003G031082P03LogDown = q11EdgeS003G031082P03LogY := by
  have hBridge1 : q11EdgeS003G031082P03LogDown = N3.frac (833584444383) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((833584444383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-265927183393 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P03LogDown - (1 : Rat)) = N3.frac (-265927183393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((833584444383 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1933096072159 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P03LogDown + (1 : Rat)) = N3.frac (1933096072159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-265927183393 : Int) * 1099511627776 * (1933096072159 : Int) = (-265927183393 : Int) * 1099511627776 * (1933096072159 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P03LogDown - (1 : Rat)) / (q11EdgeS003G031082P03LogDown + (1 : Rat))) = N3.frac (-265927183393) (1933096072159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P03LogDown = ((q11EdgeS003G031082P03LogDown - (1 : Rat)) / (q11EdgeS003G031082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P03LogDown = N3.frac (-265927183393) (1933096072159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt23 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-265927183393 : Int) * 1933096072159 = (-265927183393 : Int) * 1933096072159 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P03LogDown = q11EdgeS003G031082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P03LogH0 : Rat := ((362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764 : Rat) / 360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495)
def q11EdgeS003G031082P03LogH1 : Rat := ((32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181 : Rat) / 96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895)
def q11EdgeS003G031082P03LogH2 : Rat := ((5236891368029685227180722249019312450229387397105925539478872968663586823584 : Rat) / 25830084640314733843888657610203872442861882197546619755674482255630833365295)
def q11EdgeS003G031082P03LogH3 : Rat := ((200444511238532621696657265675438960591176246125145 : Rat) / 1382448457162718304724735605108501526609451401415139)
def q11EdgeS003G031082P03LogH4 : Rat := ((41741920067968099379066132 : Rat) / 369949181995458819757206819)
def q11EdgeS003G031082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P03LogP1 : Rat := ((70717266867334254992449 : Rat) / 3736860424196553734921281)
def q11EdgeS003G031082P03LogP2 : Rat := ((5000931833185771194694397732174543081047017601 : Rat) / 13964125829926447522472076819277793198075266680961)
def q11EdgeS003G031082P03LogP3 : Rat := ((353652231032745294794544612614323572909020958086268522130236225094849 : Rat) / 52181989172352997664421530525664388773458347873831555061968651021476431041)
def q11EdgeS003G031082P03LogP4 : Rat := ((25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201 : Rat) / 194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521)
def q11EdgeS003G031082P03LogP5 : Rat := ((1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249 : Rat) / 728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401)
def q11EdgeS003G031082P03LogP6 : Rat := ((125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801 : Rat) / 2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681)
theorem q11EdgeS003G031082P03LogH6_exact : hsum (q11EdgeS003G031082P03LogY ^ 2) 6 0 = q11EdgeS003G031082P03LogH6 := by
  have hBridge1 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt2 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge6 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge8 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P03LogH5_exact : hsum (q11EdgeS003G031082P03LogY ^ 2) 5 1 = q11EdgeS003G031082P03LogH5 := by
  have hBridge1 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt2 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge6 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge8 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70717266867334254992449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3736860424196553734921281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH6)) = q11EdgeS003G031082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 5 0 q11EdgeS003G031082P03LogH6 q11EdgeS003G031082P03LogH5 q11EdgeS003G031082P03LogH6_exact hBridge32
theorem q11EdgeS003G031082P03LogH4_exact : hsum (q11EdgeS003G031082P03LogY ^ 2) 4 2 = q11EdgeS003G031082P03LogH4 := by
  have hBridge1 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt2 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge6 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge8 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogH4 = N3.frac (41741920067968099379066132) (369949181995458819757206819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41105464666162091084134091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70717266867334254992449 : Int) * (1 : Int) * (41105464666162091084134091 : Int) = (70717266867334254992449 : Int) * 3736860424196553734921281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH5) = N3.frac (70717266867334254992449) (41105464666162091084134091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41105464666162091084134091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369949181995458819757206819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41105464666162091084134091 + (70717266867334254992449 : Int) * 9) * (369949181995458819757206819 : Int) = (41741920067968099379066132 : Int) * 9 * 41105464666162091084134091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH5)) = N3.frac (41741920067968099379066132) (369949181995458819757206819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369949181995458819757206819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369949181995458819757206819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41741920067968099379066132 : Int) * 369949181995458819757206819 = (41741920067968099379066132 : Int) * 369949181995458819757206819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH5)) = q11EdgeS003G031082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 4 1 q11EdgeS003G031082P03LogH5 q11EdgeS003G031082P03LogH4 q11EdgeS003G031082P03LogH5_exact hBridge32
theorem q11EdgeS003G031082P03LogH3_exact : hsum (q11EdgeS003G031082P03LogY ^ 2) 3 3 = q11EdgeS003G031082P03LogH3 := by
  have hBridge1 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt2 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge6 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge8 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogH3 = N3.frac (200444511238532621696657265675438960591176246125145) (1382448457162718304724735605108501526609451401415139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P03LogH4 = N3.frac (41741920067968099379066132) (369949181995458819757206819) := rfl
  have hInt19 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369949181995458819757206819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1382448457162718304724735605108501526609451401415139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70717266867334254992449 : Int) * (41741920067968099379066132 : Int) * (1382448457162718304724735605108501526609451401415139 : Int) = (2951874501001435307409322088510171075540331637268 : Int) * 3736860424196553734921281 * 369949181995458819757206819 := rfl
  have hBridge23 : ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH4) = N3.frac (2951874501001435307409322088510171075540331637268) (1382448457162718304724735605108501526609451401415139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1382448457162718304724735605108501526609451401415139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1382448457162718304724735605108501526609451401415139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1382448457162718304724735605108501526609451401415139 + (2951874501001435307409322088510171075540331637268 : Int) * 7) * (1382448457162718304724735605108501526609451401415139 : Int) = (200444511238532621696657265675438960591176246125145 : Int) * 7 * 1382448457162718304724735605108501526609451401415139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH4)) = N3.frac (200444511238532621696657265675438960591176246125145) (1382448457162718304724735605108501526609451401415139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1382448457162718304724735605108501526609451401415139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1382448457162718304724735605108501526609451401415139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200444511238532621696657265675438960591176246125145 : Int) * 1382448457162718304724735605108501526609451401415139 = (200444511238532621696657265675438960591176246125145 : Int) * 1382448457162718304724735605108501526609451401415139 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH4)) = q11EdgeS003G031082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 3 2 q11EdgeS003G031082P03LogH4 q11EdgeS003G031082P03LogH3 q11EdgeS003G031082P03LogH4_exact hBridge32
theorem q11EdgeS003G031082P03LogH2_exact : hsum (q11EdgeS003G031082P03LogY ^ 2) 2 4 = q11EdgeS003G031082P03LogH2 := by
  have hBridge1 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt2 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge6 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge8 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogH2 = N3.frac (5236891368029685227180722249019312450229387397105925539478872968663586823584) (25830084640314733843888657610203872442861882197546619755674482255630833365295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P03LogH3 = N3.frac (200444511238532621696657265675438960591176246125145) (1382448457162718304724735605108501526609451401415139) := rfl
  have hInt19 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1382448457162718304724735605108501526609451401415139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5166016928062946768777731522040774488572376439509323951134896451126166673059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70717266867334254992449 : Int) * (200444511238532621696657265675438960591176246125145 : Int) * (5166016928062946768777731522040774488572376439509323951134896451126166673059 : Int) = (14174887993347691680598145395707592331402191519320317668795303507484030105 : Int) * 3736860424196553734921281 * 1382448457162718304724735605108501526609451401415139 := rfl
  have hBridge23 : ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH3) = N3.frac (14174887993347691680598145395707592331402191519320317668795303507484030105) (5166016928062946768777731522040774488572376439509323951134896451126166673059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5166016928062946768777731522040774488572376439509323951134896451126166673059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25830084640314733843888657610203872442861882197546619755674482255630833365295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5166016928062946768777731522040774488572376439509323951134896451126166673059 + (14174887993347691680598145395707592331402191519320317668795303507484030105 : Int) * 5) * (25830084640314733843888657610203872442861882197546619755674482255630833365295 : Int) = (5236891368029685227180722249019312450229387397105925539478872968663586823584 : Int) * 5 * 5166016928062946768777731522040774488572376439509323951134896451126166673059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH3)) = N3.frac (5236891368029685227180722249019312450229387397105925539478872968663586823584) (25830084640314733843888657610203872442861882197546619755674482255630833365295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25830084640314733843888657610203872442861882197546619755674482255630833365295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25830084640314733843888657610203872442861882197546619755674482255630833365295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5236891368029685227180722249019312450229387397105925539478872968663586823584 : Int) * 25830084640314733843888657610203872442861882197546619755674482255630833365295 = (5236891368029685227180722249019312450229387397105925539478872968663586823584 : Int) * 25830084640314733843888657610203872442861882197546619755674482255630833365295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH3)) = q11EdgeS003G031082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 2 3 q11EdgeS003G031082P03LogH3 q11EdgeS003G031082P03LogH2 q11EdgeS003G031082P03LogH3_exact hBridge32
theorem q11EdgeS003G031082P03LogH1_exact : hsum (q11EdgeS003G031082P03LogY ^ 2) 1 5 = q11EdgeS003G031082P03LogH1 := by
  have hBridge1 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt2 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge6 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge8 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogH1 = N3.frac (32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181) (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P03LogH2 = N3.frac (5236891368029685227180722249019312450229387397105925539478872968663586823584) (25830084640314733843888657610203872442861882197546619755674482255630833365295) := rfl
  have hInt19 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25830084640314733843888657610203872442861882197546619755674482255630833365295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70717266867334254992449 : Int) * (5236891368029685227180722249019312450229387397105925539478872968663586823584 : Int) * (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) = (370338644428194419273223653037322286744631560507772835415095940739027064684350254818666325815117216 : Int) * 3736860424196553734921281 * 25830084640314733843888657610203872442861882197546619755674482255630833365295 := rfl
  have hBridge23 : ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH2) = N3.frac (370338644428194419273223653037322286744631560507772835415095940739027064684350254818666325815117216) (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 + (370338644428194419273223653037322286744631560507772835415095940739027064684350254818666325815117216 : Int) * 3) * (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) = (32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181 : Int) * 3 * 96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH2)) = N3.frac (32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181) (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181 : Int) * 96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 = (32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181 : Int) * 96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH2)) = q11EdgeS003G031082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 1 4 q11EdgeS003G031082P03LogH2 q11EdgeS003G031082P03LogH1 q11EdgeS003G031082P03LogH2_exact hBridge32
theorem q11EdgeS003G031082P03LogH0_exact : hsum (q11EdgeS003G031082P03LogY ^ 2) 0 6 = q11EdgeS003G031082P03LogH0 := by
  have hBridge1 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt2 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge6 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge8 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P03LogH0 = N3.frac (362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764) (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P03LogH1 = N3.frac (32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181) (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895) := rfl
  have hInt19 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (70717266867334254992449 : Int) * (32544812326441328890842421308305174469157779188458623388809987144956042707317065619988782344195898181 : Int) * (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) = (2301480178436260841590249388615314365492082154392463117639951608993471502161823172155668717866737368138460773392466927835269 : Int) * 3736860424196553734921281 * 96523421046039403414707592965803556547239442883852551660184673612651046927898146095510348055142342895 := rfl
  have hBridge23 : ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH1) = N3.frac (2301480178436260841590249388615314365492082154392463117639951608993471502161823172155668717866737368138460773392466927835269) (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 + (2301480178436260841590249388615314365492082154392463117639951608993471502161823172155668717866737368138460773392466927835269 : Int) * 1) * (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) = (362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764 : Int) * 1 * 360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH1)) = N3.frac (362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764) (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764 : Int) * 360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 = (362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764 : Int) * 360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P03LogY ^ 2) * q11EdgeS003G031082P03LogH1)) = q11EdgeS003G031082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 0 5 q11EdgeS003G031082P03LogH1 q11EdgeS003G031082P03LogH0 q11EdgeS003G031082P03LogH1_exact hBridge32
theorem q11EdgeS003G031082P03LogP0_exact : (q11EdgeS003G031082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P03LogP0 := by
  have hBridge1 : q11EdgeS003G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P03LogP1_exact : (q11EdgeS003G031082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P03LogP1 := by
  have hBridge1 : q11EdgeS003G031082P03LogP1 = N3.frac (70717266867334254992449) (3736860424196553734921281) := rfl
  have hBridge2 : q11EdgeS003G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt4 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge8 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge10 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (70717266867334254992449 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1 * 3736860424196553734921281 := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogP0 * (q11EdgeS003G031082P03LogY ^ 2)) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70717266867334254992449 : Int) * 3736860424196553734921281 = (70717266867334254992449 : Int) * 3736860424196553734921281 := rfl
  have hBridge19 : (q11EdgeS003G031082P03LogP0 * (q11EdgeS003G031082P03LogY ^ 2)) = q11EdgeS003G031082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 0 q11EdgeS003G031082P03LogP0 q11EdgeS003G031082P03LogP1 q11EdgeS003G031082P03LogP0_exact hBridge19
theorem q11EdgeS003G031082P03LogP2_exact : (q11EdgeS003G031082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P03LogP2 := by
  have hBridge1 : q11EdgeS003G031082P03LogP2 = N3.frac (5000931833185771194694397732174543081047017601) (13964125829926447522472076819277793198075266680961) := rfl
  have hBridge2 : q11EdgeS003G031082P03LogP1 = N3.frac (70717266867334254992449) (3736860424196553734921281) := rfl
  have hBridge3 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt4 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge8 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge10 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge9.trans hBridge8
  have hInt11 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13964125829926447522472076819277793198075266680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70717266867334254992449 : Int) * (70717266867334254992449 : Int) * (13964125829926447522472076819277793198075266680961 : Int) = (5000931833185771194694397732174543081047017601 : Int) * 3736860424196553734921281 * 3736860424196553734921281 := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogP1 * (q11EdgeS003G031082P03LogY ^ 2)) = N3.frac (5000931833185771194694397732174543081047017601) (13964125829926447522472076819277793198075266680961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13964125829926447522472076819277793198075266680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13964125829926447522472076819277793198075266680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5000931833185771194694397732174543081047017601 : Int) * 13964125829926447522472076819277793198075266680961 = (5000931833185771194694397732174543081047017601 : Int) * 13964125829926447522472076819277793198075266680961 := rfl
  have hBridge19 : (q11EdgeS003G031082P03LogP1 * (q11EdgeS003G031082P03LogY ^ 2)) = q11EdgeS003G031082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 1 q11EdgeS003G031082P03LogP1 q11EdgeS003G031082P03LogP2 q11EdgeS003G031082P03LogP1_exact hBridge19
theorem q11EdgeS003G031082P03LogP3_exact : (q11EdgeS003G031082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P03LogP3 := by
  have hBridge1 : q11EdgeS003G031082P03LogP3 = N3.frac (353652231032745294794544612614323572909020958086268522130236225094849) (52181989172352997664421530525664388773458347873831555061968651021476431041) := rfl
  have hBridge2 : q11EdgeS003G031082P03LogP2 = N3.frac (5000931833185771194694397732174543081047017601) (13964125829926447522472076819277793198075266680961) := rfl
  have hBridge3 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt4 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge8 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge10 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge9.trans hBridge8
  have hInt11 : (13964125829926447522472076819277793198075266680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52181989172352997664421530525664388773458347873831555061968651021476431041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5000931833185771194694397732174543081047017601 : Int) * (70717266867334254992449 : Int) * (52181989172352997664421530525664388773458347873831555061968651021476431041 : Int) = (353652231032745294794544612614323572909020958086268522130236225094849 : Int) * 13964125829926447522472076819277793198075266680961 * 3736860424196553734921281 := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogP2 * (q11EdgeS003G031082P03LogY ^ 2)) = N3.frac (353652231032745294794544612614323572909020958086268522130236225094849) (52181989172352997664421530525664388773458347873831555061968651021476431041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52181989172352997664421530525664388773458347873831555061968651021476431041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52181989172352997664421530525664388773458347873831555061968651021476431041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353652231032745294794544612614323572909020958086268522130236225094849 : Int) * 52181989172352997664421530525664388773458347873831555061968651021476431041 = (353652231032745294794544612614323572909020958086268522130236225094849 : Int) * 52181989172352997664421530525664388773458347873831555061968651021476431041 := rfl
  have hBridge19 : (q11EdgeS003G031082P03LogP2 * (q11EdgeS003G031082P03LogY ^ 2)) = q11EdgeS003G031082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 2 q11EdgeS003G031082P03LogP2 q11EdgeS003G031082P03LogP3 q11EdgeS003G031082P03LogP2_exact hBridge19
theorem q11EdgeS003G031082P03LogP4_exact : (q11EdgeS003G031082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P03LogP4 := by
  have hBridge1 : q11EdgeS003G031082P03LogP4 = N3.frac (25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201) (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521) := rfl
  have hBridge2 : q11EdgeS003G031082P03LogP3 = N3.frac (353652231032745294794544612614323572909020958086268522130236225094849) (52181989172352997664421530525664388773458347873831555061968651021476431041) := rfl
  have hBridge3 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt4 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge8 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge10 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge9.trans hBridge8
  have hInt11 : (52181989172352997664421530525664388773458347873831555061968651021476431041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (353652231032745294794544612614323572909020958086268522130236225094849 : Int) * (70717266867334254992449 : Int) * (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 : Int) = (25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201 : Int) * 52181989172352997664421530525664388773458347873831555061968651021476431041 * 3736860424196553734921281 := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogP3 * (q11EdgeS003G031082P03LogY ^ 2)) = N3.frac (25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201) (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201 : Int) * 194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 = (25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201 : Int) * 194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 := rfl
  have hBridge19 : (q11EdgeS003G031082P03LogP3 * (q11EdgeS003G031082P03LogY ^ 2)) = q11EdgeS003G031082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 3 q11EdgeS003G031082P03LogP3 q11EdgeS003G031082P03LogP4 q11EdgeS003G031082P03LogP3_exact hBridge19
theorem q11EdgeS003G031082P03LogP5_exact : (q11EdgeS003G031082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P03LogP5 := by
  have hBridge1 : q11EdgeS003G031082P03LogP5 = N3.frac (1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249) (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401) := rfl
  have hBridge2 : q11EdgeS003G031082P03LogP4 = N3.frac (25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201) (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521) := rfl
  have hBridge3 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt4 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge8 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge10 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge9.trans hBridge8
  have hInt11 : (194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25009319200170798051437819587967545440591960960694620189014718890138347618881748016803795201 : Int) * (70717266867334254992449 : Int) * (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 : Int) = (1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249 : Int) * 194996810194018996797389076698593043529776652290611215475120552752830397834137668879818884959883521 * 3736860424196553734921281 := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogP4 * (q11EdgeS003G031082P03LogY ^ 2)) = N3.frac (1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249) (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249 : Int) * 728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 = (1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249 : Int) * 728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 := rfl
  have hBridge19 : (q11EdgeS003G031082P03LogP4 * (q11EdgeS003G031082P03LogY ^ 2)) = q11EdgeS003G031082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 4 q11EdgeS003G031082P03LogP4 q11EdgeS003G031082P03LogP5 q11EdgeS003G031082P03LogP4_exact hBridge19
theorem q11EdgeS003G031082P03LogP6_exact : (q11EdgeS003G031082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P03LogP6 := by
  have hBridge1 : q11EdgeS003G031082P03LogP6 = N3.frac (125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801) (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681) := rfl
  have hBridge2 : q11EdgeS003G031082P03LogP5 = N3.frac (1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249) (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401) := rfl
  have hBridge3 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hInt4 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge8 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge10 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge9.trans hBridge8
  have hInt11 : (728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1768590700048824807584299601681094545357259913904789283886766940601973620930247633663676641420711578557024797437249 : Int) * (70717266867334254992449 : Int) * (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 : Int) = (125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801 : Int) * 728675862858596701977716541824689800712547898726152636809409801753916287598411702728297216729813742080522872412343864110401 * 3736860424196553734921281 := rfl
  have hBridge15 : (q11EdgeS003G031082P03LogP5 * (q11EdgeS003G031082P03LogY ^ 2)) = N3.frac (125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801) (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801 : Int) * 2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 = (125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801 : Int) * 2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 := rfl
  have hBridge19 : (q11EdgeS003G031082P03LogP5 * (q11EdgeS003G031082P03LogY ^ 2)) = q11EdgeS003G031082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03LogY ^ 2) 5 q11EdgeS003G031082P03LogP5 q11EdgeS003G031082P03LogP6 q11EdgeS003G031082P03LogP5_exact hBridge19
def q11EdgeS003G031082P03LogPositive : QI := ⟨((609903490119 : Rat) / 549755813888), ((1219806980269 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P03LogPositive_exact : logPos q11EdgeS003G031082P03LogArgument q11EdgeS003G031082P03LogK = q11EdgeS003G031082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P03LogArgument q11EdgeS003G031082P03LogK q11EdgeS003G031082P03LogDown q11EdgeS003G031082P03LogUp q11EdgeS003G031082P03LogY q11EdgeS003G031082P03LogH0 q11EdgeS003G031082P03LogP6 q11EdgeS003G031082P03LogPositive
    q11EdgeS003G031082P03LogDown_exact q11EdgeS003G031082P03LogUp_exact q11EdgeS003G031082P03LogY_exact q11EdgeS003G031082P03LogH0_exact q11EdgeS003G031082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P03LogDown = N3.frac (833584444383) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082P03LogUp = N3.frac (26049513887) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G031082P03LogY = N3.frac (-265927183393) (1933096072159) := rfl
  have hBridge7 : q11EdgeS003G031082P03LogH0 = N3.frac (362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764) (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495) := rfl
  have hBridge8 : q11EdgeS003G031082P03LogP6 = N3.frac (125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801) (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (833584444383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833584444382 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1933096072159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1933096072158 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-265927183393 : Int) * 1 < (0 : Int) * 1933096072159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265927183392 rfl
  have hBridge16 : q11EdgeS003G031082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082P03LogY) = N3.frac (265927183393) (1933096072159) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-265927183393) (1933096072159))
  have hInt18 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-265927183393 : Int) * (362996032293441628320559937591836765718203292023838018338297803477182033863375616022662790999124539697997282617502679662483764 : Int) * (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 : Int) = (-96530512450629402285542085116433010376864622196479506830374217100725659810030623748102997266221421170716032209440286166274251251112931252 : Int) * 1933096072159 * 360694552115005367478969688203221451352711209869445555220657851868188562361213792850507122281257802329858821844110212734648495 := rfl
  have hBridge22 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0) = N3.frac (-96530512450629402285542085116433010376864622196479506830374217100725659810030623748102997266221421170716032209440286166274251251112931252) (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-96530512450629402285542085116433010376864622196479506830374217100725659810030623748102997266221421170716032209440286166274251251112931252 : Int) * (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 : Int) = (-193061024901258804571084170232866020753729244392959013660748434201451319620061247496205994532442842341432064418880572332548502502225862504 : Int) * 1 * 697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) = N3.frac (-193061024901258804571084170232866020753729244392959013660748434201451319620061247496205994532442842341432064418880572332548502502225862504) (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5263743269015724712950684868673700614447786737249053902387897216006711104506823362437709214801857677074121191493786760273472850231614091394522765581160827677279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265927183393 : Int) * (125069900514438254118759032091354178733978253152450873818551896480573413579320554226368011086888679075837615007229340413312176419046332801 : Int) * (5263743269015724712950684868673700614447786737249053902387897216006711104506823362437709214801857677074121191493786760273472850231614091394522765581160827677279 : Int) = (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793 : Int) * 1933096072159 * 2722959993983565486189295798418860261643109870044678996715065103877059532398848564204362158102488810983329891400988428236129430271828472258828343681 := rfl
  have hBridge32 : ((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) = N3.frac (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793) (5263743269015724712950684868673700614447786737249053902387897216006711104506823362437709214801857677074121191493786760273472850231614091394522765581160827677279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1933096072159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-265927183393 : Int) * (-265927183393 : Int) * (3736860424196553734921281 : Int) = (70717266867334254992449 : Int) * 1933096072159 * 1933096072159 := rfl
  have hBridge37 : (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) = N3.frac (70717266867334254992449) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082P03LogY ^ 2) = (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogY) := pow_two q11EdgeS003G031082P03LogY
  have hBridge39 : (q11EdgeS003G031082P03LogY ^ 2) = N3.frac (70717266867334254992449) (3736860424196553734921281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3736860424196553734921281 - (70717266867334254992449 : Int) * 1) * (3736860424196553734921281 : Int) = (3666143157329219479928832 : Int) * 1 * 3736860424196553734921281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2)) = N3.frac (3666143157329219479928832) (3736860424196553734921281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5263743269015724712950684868673700614447786737249053902387897216006711104506823362437709214801857677074121191493786760273472850231614091394522765581160827677279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3736860424196553734921281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5164130895198965795841684467268780883160835919379914505762605965197076533268987501941392371094143706302309210900477137018528837137959288207901912901588235583488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3666143157329219479928832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793 : Int) * 3736860424196553734921281 * (5164130895198965795841684467268780883160835919379914505762605965197076533268987501941392371094143706302309210900477137018528837137959288207901912901588235583488 : Int) = (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793 : Int) * 5263743269015724712950684868673700614447786737249053902387897216006711104506823362437709214801857677074121191493786760273472850231614091394522765581160827677279 * (3666143157329219479928832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))) = N3.frac (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793) (5164130895198965795841684467268780883160835919379914505762605965197076533268987501941392371094143706302309210900477137018528837137959288207901912901588235583488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5164130895198965795841684467268780883160835919379914505762605965197076533268987501941392371094143706302309210900477137018528837137959288207901912901588235583488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793 : Int) * (2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 : Int) = (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793 : Int) * 1 * 5164130895198965795841684467268780883160835919379914505762605965197076533268987501941392371094143706302309210900477137018528837137959288207901912901588235583488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2)))) = N3.frac (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793) (2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G031082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G031082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G031082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((26049513887 : Int) * 1099511627776 - (833584444383 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G031082P03LogUp - q11EdgeS003G031082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (833584444383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (833584444383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (833584444383 : Int) = (1 : Int) * 1099511627776 * (833584444383 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082P03LogUp - q11EdgeS003G031082P03LogDown) / q11EdgeS003G031082P03LogDown) = N3.frac (1) (833584444383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-193061024901258804571084170232866020753729244392959013660748434201451319620061247496205994532442842341432064418880572332548502502225862504 : Int) * 2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 - (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793 : Int) * 697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705) * (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) = (-117964892570273818130689512086220976076988758577472517996723999815022894097563646665840232951992555203686715667389596607645933605767686034306232952894374954561733 : Int) * 697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 * 2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) = N3.frac (-117964892570273818130689512086220976076988758577472517996723999815022894097563646665840232951992555203686715667389596607645933605767686034306232952894374954561733) (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-117964892570273818130689512086220976076988758577472517996723999815022894097563646665840232951992555203686715667389596607645933605767686034306232952894374954561733 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760) * (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 : Int) = (45075708817283788489964714218427694342748153063091614013703886514541714949999156364181862121657049689427758424546005020937706832060937374148912723676988715203072371519083101259 : Int) * 426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) + ((q11EdgeS003G031082P03LogK : Rat) * L2.lo)) = N3.frac (45075708817283788489964714218427694342748153063091614013703886514541714949999156364181862121657049689427758424546005020937706832060937374148912723676988715203072371519083101259) (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-193061024901258804571084170232866020753729244392959013660748434201451319620061247496205994532442842341432064418880572332548502502225862504 : Int) * 2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 + (33259486371047286647413970728532715017907535486545583909369152381077397414708013576089767320611703018375791201115205828901293557147704160935638373793 : Int) * 697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705) * (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) = (-117964892559298187628243907492574365736572962621563031286163957124931073811808105518986588471882931987884853671325585511277915682230259160447490579785614291210043 : Int) * 697257221942666601918798700301868305780377337114073917984154629982437770102831409526969994353153769345922527391844801245646907810020750705 * 2582065447599482897920842233634390441580417959689957252881302982598538266634493750970696185547071853151154605450238568509264418568979644103950956450794117791744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) = N3.frac (-117964892559298187628243907492574365736572962621563031286163957124931073811808105518986588471882931987884853671325585511277915682230259160447490579785614291210043) (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (833584444383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-117964892559298187628243907492574365736572962621563031286163957124931073811808105518986588471882931987884853671325585511277915682230259160447490579785614291210043 : Int) * 833584444383 + (1 : Int) * 426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760) * (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) = (-117964892558787092679526072118959826427277375685921320622237426650423377959949920767720996585219265819441956585237075291997252198760149544420599297804286258155323 : Int) * 426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 * 833584444383 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) + ((q11EdgeS003G031082P03LogUp - q11EdgeS003G031082P03LogDown) / q11EdgeS003G031082P03LogDown)) = N3.frac (-117964892558787092679526072118959826427277375685921320622237426650423377959949920767720996585219265819441956585237075291997252198760149544420599297804286258155323) (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-117964892558787092679526072118959826427277375685921320622237426650423377959949920767720996585219265819441956585237075291997252198760149544420599297804286258155323 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760) * (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 : Int) = (45075708818379247994284431774901328967803967885159880521826150527002156733052035304990802436404161231372747516741807235292084810081234922203959845985514943055008122063513076661 : Int) * 426040798853914678156938968549674422860768963348842946725414992128758813994691468910164870615266855769940509899289363804028629063881641277151907814381029435637760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) + ((q11EdgeS003G031082P03LogUp - q11EdgeS003G031082P03LogDown) / q11EdgeS003G031082P03LogDown)) + ((q11EdgeS003G031082P03LogK : Rat) * L2.hi)) = N3.frac (45075708818379247994284431774901328967803967885159880521826150527002156733052035304990802436404161231372747516741807235292084810081234922203959845985514943055008122063513076661) (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1219806980238 : Int) * 40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 ≤ (45075708817283788489964714218427694342748153063091614013703886514541714949999156364181862121657049689427758424546005020937706832060937374148912723676988715203072371519083101259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23899765721581015943578550591026000171883843177649893351359504985845996860348011192827223766600486728109893732915427433380936023054734180441556238507772517279682512297324969984 rfl
  have hInt115 : (45075708817283788489964714218427694342748153063091614013703886514541714949999156364181862121657049689427758424546005020937706832060937374148912723676988715203072371519083101259 : Int) * 1099511627776 < ((1219806980238 : Int)+1) * 40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16730651039236957971229624357635272149890540686642532445665697968327931781418677050100792000999272924022189196628007072465910468175433330273156649674012058720317487702675030015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) + ((q11EdgeS003G031082P03LogK : Rat) * L2.lo))) = N3.frac (1219806980238) 1099511627776 := root129_rdn_cert (1219806980238 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1219806980269 : Int)-1) * 40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 < (45075708818379247994284431774901328967803967885159880521826150527002156733052035304990802436404161231372747516741807235292084810081234922203959845985514943055008122063513076661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9457725654304552550224515153382220384959842588971149007408908053182912499256083586213140016779954970918436665539795783040448316016153160832405262125180230954162976597984935935 rfl
  have hInt119 : (45075708818379247994284431774901328967803967885159880521826150527002156733052035304990802436404161231372747516741807235292084810081234922203959845985514943055008122063513076661 : Int) * 1099511627776 ≤ (1219806980269 : Int) * 40630416760817973914808174948661272321774383864292425797025202954173928641766688242928015767599759652132082929543434505846846491230167510714712888181784576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31172691106513421364583659795279051936814541275321276789616294900991016142510604656714875750819804681213646264003638722806398175214014349882307626056604345045837023402015064064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) + ((q11EdgeS003G031082P03LogUp - q11EdgeS003G031082P03LogDown) / q11EdgeS003G031082P03LogDown)) + ((q11EdgeS003G031082P03LogK : Rat) * L2.hi))) = N3.frac (1219806980269) 1099511627776 := root129_rup_cert (1219806980269 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082P03LogPositive.lo = N3.frac (609903490119) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G031082P03LogPositive.hi = N3.frac (1219806980269) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1219806980238 : Int) * 549755813888 = (609903490119 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) + ((q11EdgeS003G031082P03LogK : Rat) * L2.lo))) = q11EdgeS003G031082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1219806980269 : Int) * 1099511627776 = (1219806980269 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082P03LogY * q11EdgeS003G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P03LogY) * q11EdgeS003G031082P03LogP6) / ((1 : Rat) - (q11EdgeS003G031082P03LogY ^ 2))))) + ((q11EdgeS003G031082P03LogUp - q11EdgeS003G031082P03LogDown) / q11EdgeS003G031082P03LogDown)) + ((q11EdgeS003G031082P03LogK : Rat) * L2.hi))) = q11EdgeS003G031082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082P03LogValue : QI := ⟨((609903490119 : Rat) / 549755813888), ((1219806980269 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P03LogValue_exact : logI q11EdgeS003G031082P03LogArgument = q11EdgeS003G031082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P03LogArgument q11EdgeS003G031082P03LogK q11EdgeS003G031082P03LogPositive q11EdgeS003G031082P03LogValue q11EdgeS003G031082P03LogK_exact q11EdgeS003G031082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P03LogArgument = N3.frac (319273170987260355204932398067270461135201) (105281644320151800205961047915046626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (105281644320151800205961047915046626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105281644320151800205961047915046626562499 rfl
  have hInt7 : (0 : Int) * 105281644320151800205961047915046626562500 < (319273170987260355204932398067270461135201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319273170987260355204932398067270461135200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P03LogPositive.lo = N3.frac (609903490119) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G031082P03LogPositive.hi = N3.frac (1219806980269) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082P03LogValue.lo = N3.frac (609903490119) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G031082P03LogValue.hi = N3.frac (1219806980269) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (609903490119 : Int) * 549755813888 = (609903490119 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G031082P03LogPositive.lo = q11EdgeS003G031082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1219806980269 : Int) * 1099511627776 = (1219806980269 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082P03LogPositive.hi = q11EdgeS003G031082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P03AtanMagnitude : Rat := ((547407324591966312399 : Rat) / 140065670206250000000)
def q11EdgeS003G031082P03AtanReduced : Rat := ((140065670206250000000 : Rat) / 547407324591966312399)
def q11EdgeS003G031082P03AtanRatio : Rat := ((12855356233033687601 : Rat) / 2329694968574115249596)
def q11EdgeS003G031082P03AtanDown : Rat := ((758394009 : Rat) / 137438953472)
def q11EdgeS003G031082P03AtanUp : Rat := ((6067152073 : Rat) / 1099511627776)
def q11EdgeS003G031082P03AtanIndex : Nat := 1
theorem q11EdgeS003G031082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P03AtanArgument = q11EdgeS003G031082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P03AtanArgument = N3.frac (547407324591966312399) (140065670206250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (140065670206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140065670206249999999 rfl
  have hInt5 : (0 : Int) * 140065670206250000000 ≤ (547407324591966312399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547407324591966312399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P03AtanMagnitude = N3.frac (547407324591966312399) (140065670206250000000) := rfl
  have hInt8 : (140065670206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (140065670206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (547407324591966312399 : Int) * 140065670206250000000 = (547407324591966312399 : Int) * 140065670206250000000 := rfl
  have hBridge11 : q11EdgeS003G031082P03AtanArgument = q11EdgeS003G031082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P03AtanMagnitude = q11EdgeS003G031082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P03AtanMagnitude = N3.frac (547407324591966312399) (140065670206250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (140065670206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140065670206249999999 rfl
  have hInt5 : (1 : Int) * 140065670206250000000 < (547407324591966312399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407341654385716312398 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (140065670206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 140065670206250000000 * (547407324591966312399 : Int) = (140065670206250000000 : Int) * 1 * (547407324591966312399 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P03AtanMagnitude) = N3.frac (140065670206250000000) (547407324591966312399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P03AtanReduced = N3.frac (140065670206250000000) (547407324591966312399) := rfl
  have hInt14 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (140065670206250000000 : Int) * 547407324591966312399 = (140065670206250000000 : Int) * 547407324591966312399 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P03AtanMagnitude) = q11EdgeS003G031082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P03AtanIndex_exact : atIdx q11EdgeS003G031082P03AtanReduced = q11EdgeS003G031082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P03AtanReduced = N3.frac (140065670206250000000) (547407324591966312399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (547407324591966312399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547407324591966312398 rfl
  have hInt12 : (1 : Int) * 547407324591966312399 ≤ (140065670206250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573118037058033687601 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (547407324591966312399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547407324591966312398 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (140065670206250000000 : Int) * 8 < (3 : Int) * 547407324591966312399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521696612125898937196 rfl
  have hBridge25 : q11EdgeS003G031082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P03AtanIndex]
theorem q11EdgeS003G031082P03AtanRatio_exact : (q11EdgeS003G031082P03AtanReduced - (q11EdgeS003G031082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P03AtanReduced * ((q11EdgeS003G031082P03AtanIndex : Rat) / 4)) = q11EdgeS003G031082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P03AtanReduced = N3.frac (140065670206250000000) (547407324591966312399) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2189629298367865249596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((140065670206250000000 : Int) * 4 - (1 : Int) * 547407324591966312399) * (2189629298367865249596 : Int) = (12855356233033687601 : Int) * 547407324591966312399 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P03AtanReduced - ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (12855356233033687601) (2189629298367865249596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140065670206250000000 : Int) * (1 : Int) * (547407324591966312399 : Int) = (35016417551562500000 : Int) * 547407324591966312399 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P03AtanReduced * ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (35016417551562500000) (547407324591966312399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 547407324591966312399 + (35016417551562500000 : Int) * 1) * (547407324591966312399 : Int) = (582423742143528812399 : Int) * 1 * 547407324591966312399 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P03AtanReduced * ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (582423742143528812399) (547407324591966312399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2189629298367865249596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (547407324591966312399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2329694968574115249596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (582423742143528812399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12855356233033687601 : Int) * 547407324591966312399 * (2329694968574115249596 : Int) = (12855356233033687601 : Int) * 2189629298367865249596 * (582423742143528812399 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P03AtanReduced - ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P03AtanReduced * ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12855356233033687601) (2329694968574115249596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P03AtanRatio = N3.frac (12855356233033687601) (2329694968574115249596) := rfl
  have hInt35 : (2329694968574115249596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2329694968574115249596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12855356233033687601 : Int) * 2329694968574115249596 = (12855356233033687601 : Int) * 2329694968574115249596 := rfl
  have hBridge38 : ((q11EdgeS003G031082P03AtanReduced - ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P03AtanReduced * ((q11EdgeS003G031082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P03AtanDown_exact : rdn q11EdgeS003G031082P03AtanRatio = q11EdgeS003G031082P03AtanDown := by
  have hBridge1 : q11EdgeS003G031082P03AtanRatio = N3.frac (12855356233033687601) (2329694968574115249596) := rfl
  have hInt2 : 0 < (2329694968574115249596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6067152072 : Int) * 2329694968574115249596 ≤ (12855356233033687601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710799214666209842464 rfl
  have hInt4 : (12855356233033687601 : Int) * 1099511627776 < ((6067152072 : Int)+1) * 2329694968574115249596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618895753907905407131 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P03AtanRatio) = N3.frac (6067152072) 1099511627776 := root129_rdn_cert (6067152072 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6067152072 : Int) * 137438953472 = (758394009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P03AtanRatio) = q11EdgeS003G031082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P03AtanUp_exact : rup q11EdgeS003G031082P03AtanRatio = q11EdgeS003G031082P03AtanUp := by
  have hBridge1 : q11EdgeS003G031082P03AtanRatio = N3.frac (12855356233033687601) (2329694968574115249596) := rfl
  have hInt2 : 0 < (2329694968574115249596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6067152073 : Int)-1) * 2329694968574115249596 < (12855356233033687601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710799214666209842463 rfl
  have hInt4 : (12855356233033687601 : Int) * 1099511627776 ≤ (6067152073 : Int) * 2329694968574115249596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618895753907905407132 rfl
  have hBridge5 : (rup q11EdgeS003G031082P03AtanRatio) = N3.frac (6067152073) 1099511627776 := root129_rup_cert (6067152073 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P03AtanUp = N3.frac (6067152073) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6067152073 : Int) * 1099511627776 = (6067152073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P03AtanRatio) = q11EdgeS003G031082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P03AtanH0 : Rat := ((925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G031082P03AtanH1 : Rat := ((49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G031082P03AtanH2 : Rat := ((518967686264034269756667424508431444026543421145592993760564096015853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G031082P03AtanH3 : Rat := ((3924838205483216447489673387427881475096577831 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G031082P03AtanH4 : Rat := ((207778948793008405573895 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G031082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P03AtanP1 : Rat := ((575161472887092081 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G031082P03AtanP2 : Rat := ((330810719893649159001938824172910561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G031082P03AtanP3 : Rat := ((190269580900870503670682516108170215359346125384367441 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G031082P03AtanP4 : Rat := ((109435732396554403444962229022182784197351263878909860320938590105334721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G031082P03AtanP5 : Rat := ((62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G031082P03AtanP6 : Rat := ((36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G031082P03AtanH6_exact : hsum (-q11EdgeS003G031082P03AtanDown ^ 2) 6 0 = q11EdgeS003G031082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge8 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (-575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P03AtanH5_exact : hsum (-q11EdgeS003G031082P03AtanDown ^ 2) 5 1 = q11EdgeS003G031082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge8 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (-575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-575161472887092081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH6)) = q11EdgeS003G031082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P03AtanDown ^ 2) 5 0 q11EdgeS003G031082P03AtanH6 q11EdgeS003G031082P03AtanH5 q11EdgeS003G031082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6484c17b32f90867 : q11EdgeS003G031082P03AtanH4 = N3.frac (207778948793008405573895) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanH4_exact : hsum (-q11EdgeS003G031082P03AtanDown ^ 2) 4 2 = q11EdgeS003G031082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge8 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (-575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P03AtanH4 = N3.frac (207778948793008405573895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6484c17b32f90867
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-575161472887092081 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-575161472887092081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH5) = N3.frac (-575161472887092081) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-575161472887092081 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207778948793008405573895 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH5)) = N3.frac (207778948793008405573895) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207778948793008405573895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207778948793008405573895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH5)) = q11EdgeS003G031082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P03AtanDown ^ 2) 4 1 q11EdgeS003G031082P03AtanH5 q11EdgeS003G031082P03AtanH4 q11EdgeS003G031082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_abc288ef705a047c : q11EdgeS003G031082P03AtanH3 = N3.frac (3924838205483216447489673387427881475096577831) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanH3_exact : hsum (-q11EdgeS003G031082P03AtanDown ^ 2) 3 3 = q11EdgeS003G031082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge8 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (-575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P03AtanH3 = N3.frac (3924838205483216447489673387427881475096577831) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abc288ef705a047c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P03AtanH4 = N3.frac (207778948793008405573895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6484c17b32f90867
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-575161472887092081 : Int) * (207778948793008405573895 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-13278494024746488659004079747164279425055 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH4) = N3.frac (-13278494024746488659004079747164279425055) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-13278494024746488659004079747164279425055 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924838205483216447489673387427881475096577831 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH4)) = N3.frac (3924838205483216447489673387427881475096577831) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924838205483216447489673387427881475096577831 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924838205483216447489673387427881475096577831 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH4)) = q11EdgeS003G031082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P03AtanDown ^ 2) 3 2 q11EdgeS003G031082P03AtanH4 q11EdgeS003G031082P03AtanH3 q11EdgeS003G031082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff23bb99e2f32614 : q11EdgeS003G031082P03AtanH2 = N3.frac (518967686264034269756667424508431444026543421145592993760564096015853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanH2_exact : hsum (-q11EdgeS003G031082P03AtanDown ^ 2) 2 4 = q11EdgeS003G031082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge8 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (-575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P03AtanH2 = N3.frac (518967686264034269756667424508431444026543421145592993760564096015853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ff23bb99e2f32614
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P03AtanH3 = N3.frac (3924838205483216447489673387427881475096577831) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_abc288ef705a047c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-575161472887092081 : Int) * (3924838205483216447489673387427881475096577831 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-2257415723109258134523183339289288194321797662605300136080256311 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH3) = N3.frac (-2257415723109258134523183339289288194321797662605300136080256311) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-2257415723109258134523183339289288194321797662605300136080256311 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518967686264034269756667424508431444026543421145592993760564096015853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH3)) = N3.frac (518967686264034269756667424508431444026543421145592993760564096015853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518967686264034269756667424508431444026543421145592993760564096015853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518967686264034269756667424508431444026543421145592993760564096015853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH3)) = q11EdgeS003G031082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P03AtanDown ^ 2) 2 3 q11EdgeS003G031082P03AtanH3 q11EdgeS003G031082P03AtanH2 q11EdgeS003G031082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_66523c5cab4928ea : q11EdgeS003G031082P03AtanH1 = N3.frac (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanH1_exact : hsum (-q11EdgeS003G031082P03AtanDown ^ 2) 1 5 = q11EdgeS003G031082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge8 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (-575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P03AtanH1 = N3.frac (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_66523c5cab4928ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P03AtanH2 = N3.frac (518967686264034269756667424508431444026543421145592993760564096015853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ff23bb99e2f32614
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-575161472887092081 : Int) * (518967686264034269756667424508431444026543421145592993760564096015853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-298490218812428256031407193508475774989487172905356615305116353828906166484202846760093 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH2) = N3.frac (-298490218812428256031407193508475774989487172905356615305116353828906166484202846760093) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-298490218812428256031407193508475774989487172905356615305116353828906166484202846760093 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH2)) = N3.frac (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH2)) = q11EdgeS003G031082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P03AtanDown ^ 2) 1 4 q11EdgeS003G031082P03AtanH2 q11EdgeS003G031082P03AtanH1 q11EdgeS003G031082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a279caba6bbb17a : q11EdgeS003G031082P03AtanH0 = N3.frac (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanH0_exact : hsum (-q11EdgeS003G031082P03AtanDown ^ 2) 0 6 = q11EdgeS003G031082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge8 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (-575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P03AtanH0 = N3.frac (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3a279caba6bbb17a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P03AtanH1 = N3.frac (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_66523c5cab4928ea
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-575161472887092081 : Int) * (49015282709892134166066380155770136572975989761067874961086214213528313307055836883997719081 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-9397234065799592662699254747670455267157713433936068791570227889146010260818010977456058558630846483605899187 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH1) = N3.frac (-9397234065799592662699254747670455267157713433936068791570227889146010260818010977456058558630846483605899187) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-9397234065799592662699254747670455267157713433936068791570227889146010260818010977456058558630846483605899187 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH1)) = N3.frac (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P03AtanDown ^ 2)) * q11EdgeS003G031082P03AtanH1)) = q11EdgeS003G031082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P03AtanDown ^ 2) 0 5 q11EdgeS003G031082P03AtanH1 q11EdgeS003G031082P03AtanH0 q11EdgeS003G031082P03AtanH1_exact hBridge33
theorem q11EdgeS003G031082P03AtanP0_exact : (q11EdgeS003G031082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d308c39cf34ee28b : q11EdgeS003G031082P03AtanP1 = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanP1_exact : (q11EdgeS003G031082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P03AtanP1 = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d308c39cf34ee28b
  have hBridge2 : q11EdgeS003G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge10 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (575161472887092081 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03AtanP0 * (q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (575161472887092081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (575161472887092081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P03AtanP0 * (q11EdgeS003G031082P03AtanDown ^ 2)) = q11EdgeS003G031082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03AtanDown ^ 2) 0 q11EdgeS003G031082P03AtanP0 q11EdgeS003G031082P03AtanP1 q11EdgeS003G031082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_319a6a32d8ae487b : q11EdgeS003G031082P03AtanP2 = N3.frac (330810719893649159001938824172910561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanP2_exact : (q11EdgeS003G031082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P03AtanP2 = N3.frac (330810719893649159001938824172910561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_319a6a32d8ae487b
  have hBridge2 : q11EdgeS003G031082P03AtanP1 = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d308c39cf34ee28b
  have hBridge3 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge10 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (575161472887092081 : Int) * (575161472887092081 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (330810719893649159001938824172910561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03AtanP1 * (q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (330810719893649159001938824172910561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330810719893649159001938824172910561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (330810719893649159001938824172910561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P03AtanP1 * (q11EdgeS003G031082P03AtanDown ^ 2)) = q11EdgeS003G031082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03AtanDown ^ 2) 1 q11EdgeS003G031082P03AtanP1 q11EdgeS003G031082P03AtanP2 q11EdgeS003G031082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_44b4be2cea4b1fc3 : q11EdgeS003G031082P03AtanP3 = N3.frac (190269580900870503670682516108170215359346125384367441) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanP3_exact : (q11EdgeS003G031082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P03AtanP3 = N3.frac (190269580900870503670682516108170215359346125384367441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_44b4be2cea4b1fc3
  have hBridge2 : q11EdgeS003G031082P03AtanP2 = N3.frac (330810719893649159001938824172910561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_319a6a32d8ae487b
  have hBridge3 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge10 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330810719893649159001938824172910561 : Int) * (575161472887092081 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (190269580900870503670682516108170215359346125384367441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03AtanP2 * (q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (190269580900870503670682516108170215359346125384367441) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190269580900870503670682516108170215359346125384367441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (190269580900870503670682516108170215359346125384367441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P03AtanP2 * (q11EdgeS003G031082P03AtanDown ^ 2)) = q11EdgeS003G031082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03AtanDown ^ 2) 2 q11EdgeS003G031082P03AtanP2 q11EdgeS003G031082P03AtanP3 q11EdgeS003G031082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54550d45db17b18c : q11EdgeS003G031082P03AtanP4 = N3.frac (109435732396554403444962229022182784197351263878909860320938590105334721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanP4_exact : (q11EdgeS003G031082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P03AtanP4 = N3.frac (109435732396554403444962229022182784197351263878909860320938590105334721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_54550d45db17b18c
  have hBridge2 : q11EdgeS003G031082P03AtanP3 = N3.frac (190269580900870503670682516108170215359346125384367441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_44b4be2cea4b1fc3
  have hBridge3 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge10 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190269580900870503670682516108170215359346125384367441 : Int) * (575161472887092081 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (109435732396554403444962229022182784197351263878909860320938590105334721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03AtanP3 * (q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (109435732396554403444962229022182784197351263878909860320938590105334721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109435732396554403444962229022182784197351263878909860320938590105334721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (109435732396554403444962229022182784197351263878909860320938590105334721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P03AtanP3 * (q11EdgeS003G031082P03AtanDown ^ 2)) = q11EdgeS003G031082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03AtanDown ^ 2) 3 q11EdgeS003G031082P03AtanP3 q11EdgeS003G031082P03AtanP4 q11EdgeS003G031082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6da8a55a7dad285 : q11EdgeS003G031082P03AtanP5 = N3.frac (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanP5_exact : (q11EdgeS003G031082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P03AtanP5 = N3.frac (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d6da8a55a7dad285
  have hBridge2 : q11EdgeS003G031082P03AtanP4 = N3.frac (109435732396554403444962229022182784197351263878909860320938590105334721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_54550d45db17b18c
  have hBridge3 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge10 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109435732396554403444962229022182784197351263878909860320938590105334721 : Int) * (575161472887092081 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03AtanP4 * (q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P03AtanP4 * (q11EdgeS003G031082P03AtanDown ^ 2)) = q11EdgeS003G031082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03AtanDown ^ 2) 4 q11EdgeS003G031082P03AtanP4 q11EdgeS003G031082P03AtanP5 q11EdgeS003G031082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1b574552407e2cf : q11EdgeS003G031082P03AtanP6 = N3.frac (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanP6_exact : (q11EdgeS003G031082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P03AtanP6 = N3.frac (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d1b574552407e2cf
  have hBridge2 : q11EdgeS003G031082P03AtanP5 = N3.frac (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d6da8a55a7dad285
  have hBridge3 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (758394009 : Int) * (758394009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (575161472887092081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P03AtanDown ^ 2) = (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanDown) := pow_two q11EdgeS003G031082P03AtanDown
  have hBridge10 : (q11EdgeS003G031082P03AtanDown ^ 2) = N3.frac (575161472887092081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62943217031679890000904909610504883521693612629656472379827711910109694952816698853444401 : Int) * (575161472887092081 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P03AtanP5 * (q11EdgeS003G031082P03AtanDown ^ 2)) = N3.frac (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P03AtanP5 * (q11EdgeS003G031082P03AtanDown ^ 2)) = q11EdgeS003G031082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P03AtanDown ^ 2) 5 q11EdgeS003G031082P03AtanP5 q11EdgeS003G031082P03AtanP6 q11EdgeS003G031082P03AtanP5_exact hBridge19
def q11EdgeS003G031082P03AtanSeries : QI := ⟨((172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919 : Rat) / (5005 * 2 ^ 481)), ((172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G031082P03AtanShifted : QI := ⟨((746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247 : Rat) / (477313995361328125 * 2 ^ 481)), ((746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G031082P03AtanPositive : QI := ⟨((3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031 : Rat) / (477313995361328125 * 2 ^ 481)), ((3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G031082P03AtanValue : QI := ⟨((725842423509 : Rat) / 549755813888), ((362921211755 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d3cca3583e0c05f4 : q11EdgeS003G031082P03AtanSeries.lo = N3.frac (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6a182d62a7b37ed : q11EdgeS003G031082P03AtanSeries.hi = N3.frac (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanSeries_exact : atser q11EdgeS003G031082P03AtanRatio = q11EdgeS003G031082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P03AtanRatio q11EdgeS003G031082P03AtanDown q11EdgeS003G031082P03AtanUp q11EdgeS003G031082P03AtanH0 q11EdgeS003G031082P03AtanP6 q11EdgeS003G031082P03AtanSeries
    q11EdgeS003G031082P03AtanDown_exact q11EdgeS003G031082P03AtanUp_exact q11EdgeS003G031082P03AtanH0_exact q11EdgeS003G031082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P03AtanDown = N3.frac (758394009) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G031082P03AtanUp = N3.frac (6067152073) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P03AtanH0 = N3.frac (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3a279caba6bbb17a
  have hBridge7 : q11EdgeS003G031082P03AtanP6 = N3.frac (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d1b574552407e2cf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (758394009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 758394009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (758394009 : Int) * (925880030598690212170486131223480559217321930368182089758850822388968940050922414740151237064652582636826439039053 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (702181868258783340157035568537475496238386681015544461094212718424517111821699714262743989943771264338146594140021512233477 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanH0) = N3.frac (702181868258783340157035568537475496238386681015544461094212718424517111821699714262743989943771264338146594140021512233477) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (758394009 : Int) * (36202513416192905547186105690358763619025518756992802980358892287151011210340717292697156146770579700888481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (27455769285582823155288809363608895389316111843420468636421528580451634580214238843544222673048332342610835967510329 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanP6) = N3.frac (27455769285582823155288809363608895389316111843420468636421528580451634580214238843544222673048332342610835967510329) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27455769285582823155288809363608895389316111843420468636421528580451634580214238843544222673048332342610835967510329 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (27455769285582823155288809363608895389316111843420468636421528580451634580214238843544222673048332342610835967510329 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanP6) / (13 : Rat)) = N3.frac (27455769285582823155288809363608895389316111843420468636421528580451634580214238843544222673048332342610835967510329) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((702181868258783340157035568537475496238386681015544461094212718424517111821699714262743989943771264338146594140021512233477 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (27455769285582823155288809363608895389316111843420468636421528580451634580214238843544222673048332342610835967510329 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanH0) - ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanP6) / (13 : Rat))) = N3.frac (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((702181868258783340157035568537475496238386681015544461094212718424517111821699714262743989943771264338146594140021512233477 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (27455769285582823155288809363608895389316111843420468636421528580451634580214238843544222673048332342610835967510329 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (172429926216291496923713688226967401950567630882054863902938964536156383196798249880098105939977463533165715325941439484905121240357297410816728249 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanH0) + ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanP6) / (13 : Rat))) = N3.frac (172429926216291496923713688226967401950567630882054863902938964536156383196798249880098105939977463533165715325941439484905121240357297410816728249) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6067152073 : Int) * 137438953472 - (758394009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G031082P03AtanUp - q11EdgeS003G031082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((172429926216291496923713688226967401950567630882054863902938964536156383196798249880098105939977463533165715325941439484905121240357297410816728249 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanH0) + ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P03AtanUp - q11EdgeS003G031082P03AtanDown)) = N3.frac (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082P03AtanSeries.lo = N3.frac (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3cca3583e0c05f4
  have hBridge52 : q11EdgeS003G031082P03AtanSeries.hi = N3.frac (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6a182d62a7b37ed
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanH0) - ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanP6) / (13 : Rat))) = q11EdgeS003G031082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanH0) + ((q11EdgeS003G031082P03AtanDown * q11EdgeS003G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P03AtanUp - q11EdgeS003G031082P03AtanDown)) = q11EdgeS003G031082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6d7106507e61065e : q11EdgeS003G031082P03AtanShifted.lo = N3.frac (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bf49288324ba521 : q11EdgeS003G031082P03AtanShifted.hi = N3.frac (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanShifted_exact : atanS q11EdgeS003G031082P03AtanReduced = q11EdgeS003G031082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P03AtanReduced q11EdgeS003G031082P03AtanRatio q11EdgeS003G031082P03AtanIndex q11EdgeS003G031082P03AtanSeries q11EdgeS003G031082P03AtanShifted
    q11EdgeS003G031082P03AtanIndex_exact q11EdgeS003G031082P03AtanRatio_exact q11EdgeS003G031082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P03AtanSeries.lo = N3.frac (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3cca3583e0c05f4
  have hBridge9 : q11EdgeS003G031082P03AtanSeries.hi = N3.frac (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d6a182d62a7b37ed
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (172429926216291496923713688205826459600668857052482480692960115086382977077364489030053528933029704906400751416412388026657905336546953715833774919 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P03AtanSeries.lo) = N3.frac (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (172429926244712026729178629533212446157438433182367168670439174627631839813197465794219641926286730789590610994938442771150138588461521482310606009 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P03AtanSeries.hi) = N3.frac (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P03AtanShifted.lo = N3.frac (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d7106507e61065e
  have hBridge21 : q11EdgeS003G031082P03AtanShifted.hi = N3.frac (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6bf49288324ba521
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P03AtanSeries.lo) = q11EdgeS003G031082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P03AtanSeries.hi) = q11EdgeS003G031082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2b31bc8ae51f3c2e : q11EdgeS003G031082P03AtanPositive.lo = N3.frac (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfe9993077cccc8a : q11EdgeS003G031082P03AtanPositive.hi = N3.frac (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P03AtanPositive_exact : atanP q11EdgeS003G031082P03AtanMagnitude = q11EdgeS003G031082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P03AtanMagnitude q11EdgeS003G031082P03AtanReduced q11EdgeS003G031082P03AtanShifted q11EdgeS003G031082P03AtanPositive
    q11EdgeS003G031082P03AtanReduced_exact q11EdgeS003G031082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P03AtanMagnitude = N3.frac (547407324591966312399) (140065670206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (140065670206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140065670206249999999 rfl
  have hInt7 : (1 : Int) * 140065670206250000000 < (547407324591966312399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407341654385716312398 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P03AtanShifted.lo = N3.frac (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d7106507e61065e
  have hBridge24 : q11EdgeS003G031082P03AtanShifted.hi = N3.frac (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6bf49288324ba521
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (746507206807693323525103787745814456559793452377467387829052834102037488337983140333843031498011676663533296658590432690498038948015427298257137067142665561433449 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P03AtanShifted.hi) = N3.frac (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (746507206804982930585730547531970905779589713910218101423626237044942763189206771325219330859771936902371646214382558010254359099061691149723916817671062981188247 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P03AtanShifted.lo) = N3.frac (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P03AtanPositive.lo = N3.frac (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b31bc8ae51f3c2e
  have hBridge46 : q11EdgeS003G031082P03AtanPositive.hi = N3.frac (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfe9993077cccc8a
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P03AtanShifted.hi) = q11EdgeS003G031082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P03AtanShifted.lo) = q11EdgeS003G031082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P03AtanValue_exact : atanI q11EdgeS003G031082P03AtanArgument = q11EdgeS003G031082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P03AtanArgument q11EdgeS003G031082P03AtanMagnitude q11EdgeS003G031082P03AtanPositive q11EdgeS003G031082P03AtanValue
    q11EdgeS003G031082P03AtanMagnitude_exact q11EdgeS003G031082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P03AtanArgument = N3.frac (547407324591966312399) (140065670206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (140065670206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140065670206249999999 rfl
  have hInt7 : (0 : Int) * 140065670206250000000 ≤ (547407324591966312399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547407324591966312399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P03AtanPositive.lo = N3.frac (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b31bc8ae51f3c2e
  have hBridge10 : q11EdgeS003G031082P03AtanPositive.hi = N3.frac (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfe9993077cccc8a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1451684847018 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2512034175798590065097115294884628626361582500710844787058019878948735840459501983083245067978604800154512492509873947129268100802973596924396326325380391481901056 rfl
  have hInt13 : (3934636350902637409713041750683977930353495601268634544975417308535492582212238748971932280132760386159272180417625529156126248564219631467394268064273969072315031 : Int) * 1099511627776 < ((1451684847018 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 468074370330930564416605052541747212923645027677785242629876960751006582177088388754777554288694339946907679277891583951305385196102839682579673674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P03AtanPositive.lo) = N3.frac (1451684847018) 1099511627776 := root129_rdn_cert (1451684847018 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1451684847020 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2512034198735238056842169854615794498744338889971533807746334768367295978418745732454524969027548216721956387854440209166465013395603440637223275450053384300658687 rfl
  have hInt17 : (3934636350905347802667315533628469084281267941473015710577270043234530457509454602179054692884183077779623943973169899536877029272112195271330355743740953835595113 : Int) * 1099511627776 ≤ (1451684847020 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 468074347394282572671550492810581340540888638417096221941562071332446444217844639383497653239750923379463783933325321914108472603472995969752724549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS003G031082P03AtanPositive.hi) = N3.frac (1451684847020) 1099511627776 := root129_rup_cert (1451684847020 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P03AtanValue.lo = N3.frac (725842423509) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G031082P03AtanValue.hi = N3.frac (362921211755) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1451684847018 : Int) * 549755813888 = (725842423509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P03AtanPositive.lo) = q11EdgeS003G031082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1451684847020 : Int) * 274877906944 = (362921211755 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P03AtanPositive.hi) = q11EdgeS003G031082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P03 : EV := ⟨⟨((-199351571699 : Rat) / 1099511627776), ((-199351571671 : Rat) / 1099511627776)⟩, ⟨((609903490119 : Rat) / 1099511627776), ((1219806980269 : Rat) / 2199023255552)⟩, ⟨((725842423509 : Rat) / 549755813888), ((362921211755 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G031082P03AtU_exact : edge q11EdgeS003G031082P03U q11EdgeS003G031082Y = q11EdgeS003G031082P03 := by
  refine q11Edge082_exact q11EdgeS003G031082P03U q11EdgeS003G031082Y q11EdgeS003G031082P03LogArgument q11EdgeS003G031082P03AtanArgument q11EdgeS003G031082P03LogValue q11EdgeS003G031082P03AtanValue q11EdgeS003G031082P03
    q11EdgeS003G031082P03LogArgument_exact q11EdgeS003G031082P03AtanArgument_exact q11EdgeS003G031082P03LogValue_exact q11EdgeS003G031082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P03U = N3.frac (547407324591966312399) (324471330505719411250) := rfl
  have hBridge5 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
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
  have hInt17 : 0 < (324471330505719411250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324471330505719411249 rfl
  have hInt18 : (0 : Int) * 324471330505719411250 ≤ (547407324591966312399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547407324591966312399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P03LogValue.lo = N3.frac (609903490119) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G031082P03LogValue.hi = N3.frac (1219806980269) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (609903490119 : Int) * (1099511627776 : Int) = (609903490119 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.lo) = N3.frac (609903490119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1219806980269 : Int) * (2199023255552 : Int) = (1219806980269 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.hi) = N3.frac (1219806980269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P03AtanValue.lo = N3.frac (725842423509) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G031082P03AtanValue.hi = N3.frac (362921211755) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((609903490119 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-489608137657 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.lo) - (1 : Rat)) = N3.frac (-489608137657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (547407324591966312399 : Int) * (-489608137657 : Int) * (356760000770988035141407866880000 : Int) = (-268015080733273523637356257909143 : Int) * 324471330505719411250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.lo) - (1 : Rat))) = N3.frac (-268015080733273523637356257909143) (356760000770988035141407866880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (725842423509 : Int) * (2229750004818675219633799168 : Int) = (1270820068911460448484140625 : Int) * 259577064404575529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.lo) = N3.frac (1270820068911460448484140625) (2229750004818675219633799168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-268015080733273523637356257909143 : Int) * 2229750004818675219633799168 + (1270820068911460448484140625 : Int) * 356760000770988035141407866880000) * (356760000770988035141407866880000 : Int) = (-64683869707439851879893757909143 : Int) * 356760000770988035141407866880000 * 2229750004818675219633799168 := rfl
  have hBridge57 : ((q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.lo)) = N3.frac (-64683869707439851879893757909143) (356760000770988035141407866880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1219806980269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-979216275283 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.hi) - (1 : Rat)) = N3.frac (-979216275283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (324471330505719411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (547407324591966312399 : Int) * (-979216275283 : Int) * (713520001541976070282815733760000 : Int) = (-536030161449577420212361560133917 : Int) * 324471330505719411250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.hi) - (1 : Rat))) = N3.frac (-536030161449577420212361560133917) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1114875002409337609816899584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (362921211755 : Int) * (1114875002409337609816899584 : Int) = (635410034456605634680859375 : Int) * 259577064404575529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.hi) = N3.frac (635410034456605634680859375) (1114875002409337609816899584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1114875002409337609816899584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-536030161449577420212361560133917 : Int) * 1114875002409337609816899584 + (635410034456605634680859375 : Int) * 713520001541976070282815733760000) * (713520001541976070282815733760000 : Int) = (-129367739397349814016611560133917 : Int) * 713520001541976070282815733760000 * 1114875002409337609816899584 := rfl
  have hBridge77 : ((q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.hi)) = N3.frac (-129367739397349814016611560133917) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (356760000770988035141407866880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-199351571699 : Int) * 356760000770988035141407866880000 ≤ (-64683869707439851879893757909143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155028128489182573507473185964032 rfl
  have hInt80 : (-64683869707439851879893757909143 : Int) * 1099511627776 < ((-199351571699 : Int)+1) * 356760000770988035141407866880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201731872281805461633934680915967 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.lo))) = N3.frac (-199351571699) 1099511627776 := root129_rdn_cert (-199351571699 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (713520001541976070282815733760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-199351571671 : Int)-1) * 713520001541976070282815733760000 < (-129367739397349814016611560133917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319333821598212871883920829841407 rfl
  have hInt84 : (-129367739397349814016611560133917 : Int) * 1099511627776 ≤ (-199351571671 : Int) * 713520001541976070282815733760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394186179943763198398894903918592 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.hi))) = N3.frac (-199351571671) 1099511627776 := root129_rup_cert (-199351571671 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P03.g.lo = N3.frac (-199351571699) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-199351571699 : Int) * 1099511627776 = (-199351571699 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.lo))) = q11EdgeS003G031082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P03.g.hi = N3.frac (-199351571671) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-199351571671 : Int) * 1099511627776 = (-199351571671 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P03AtanValue.hi))) = q11EdgeS003G031082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P03.l.lo = N3.frac (609903490119) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (609903490119 : Int) * 1099511627776 = (609903490119 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.lo) = q11EdgeS003G031082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P03.l.hi = N3.frac (1219806980269) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1219806980269 : Int) * 2199023255552 = (1219806980269 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P03LogValue.hi) = q11EdgeS003G031082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P03.a.lo = N3.frac (725842423509) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (725842423509 : Int) * 549755813888 = (725842423509 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G031082P03AtanValue.lo = q11EdgeS003G031082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P03.a.hi = N3.frac (362921211755) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (362921211755 : Int) * 274877906944 = (362921211755 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G031082P03AtanValue.hi = q11EdgeS003G031082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P03_exact : edge (q11EdgeS003G031082X - pinnedEdge 3) q11EdgeS003G031082Y = q11EdgeS003G031082P03 := by
  rw [q11EdgeS003G031082P03U_exact]
  exact q11EdgeS003G031082P03AtU_exact

end Li2Lean.P0.Q11Data
end
