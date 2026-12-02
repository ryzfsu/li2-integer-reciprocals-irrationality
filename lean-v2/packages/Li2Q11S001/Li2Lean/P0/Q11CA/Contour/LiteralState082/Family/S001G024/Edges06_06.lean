/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082P06U : Rat := ((1754475547600122355929 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082P06LogArgument : Rat := ((3098270715634615613956693778411773361453041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082P06AtanArgument : Rat := ((1754475547600122355929 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082P06U_exact : q11EdgeS001G024082X - pinnedEdge 6 = q11EdgeS001G024082P06U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (32 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (1754475547600122355929 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 6) = N3.frac (1754475547600122355929) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P06U = N3.frac (1754475547600122355929) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1754475547600122355929 : Int) * 1253064208311491605000 = (1754475547600122355929 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 6) = q11EdgeS001G024082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P06LogArgument_exact : q11EdgeS001G024082P06U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P06LogArgument := by
  have hBridge1 : q11EdgeS001G024082P06U = N3.frac (1754475547600122355929) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1754475547600122355929 : Int) * (1754475547600122355929 : Int) * (1570169910151305226732974699985476025000000 : Int) = (3078184447126749206731068778411773361453041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082P06U * q11EdgeS001G024082P06U) = N3.frac (3078184447126749206731068778411773361453041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06U ^ 2) = (q11EdgeS001G024082P06U * q11EdgeS001G024082P06U) := pow_two q11EdgeS001G024082P06U
  have hBridge8 : (q11EdgeS001G024082P06U ^ 2) = N3.frac (3078184447126749206731068778411773361453041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3078184447126749206731068778411773361453041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (3098270715634615613956693778411773361453041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P06U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (3098270715634615613956693778411773361453041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P06LogArgument = N3.frac (3098270715634615613956693778411773361453041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3098270715634615613956693778411773361453041 : Int) * 1570169910151305226732974699985476025000000 = (3098270715634615613956693778411773361453041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082P06U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P06AtanArgument_exact : q11EdgeS001G024082P06U / q11EdgeS001G024082Y = q11EdgeS001G024082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P06U = N3.frac (1754475547600122355929) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1754475547600122355929 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (1754475547600122355929 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P06U / q11EdgeS001G024082Y) = N3.frac (1754475547600122355929) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P06AtanArgument = N3.frac (1754475547600122355929) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1754475547600122355929 : Int) * 141726033275000000000 = (1754475547600122355929 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P06U / q11EdgeS001G024082Y) = q11EdgeS001G024082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P06LogK : Int := 1
def q11EdgeS001G024082P06LogDown : Rat := ((542391090259 : Rat) / 549755813888)
def q11EdgeS001G024082P06LogUp : Rat := ((1084782180519 : Rat) / 1099511627776)
def q11EdgeS001G024082P06LogY : Rat := ((-7364723629 : Rat) / 1092146904147)
theorem q11EdgeS001G024082P06LogK_exact : logRed q11EdgeS001G024082P06LogArgument = q11EdgeS001G024082P06LogK := by
  have hBridge1 : q11EdgeS001G024082P06LogArgument = N3.frac (3098270715634615613956693778411773361453041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (501210634642645627646546471232204808484561 : Int) * 3098270715634615613956693778411773361453041 + (-988992478863838246418667044057362102446727 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P06LogArgument.num = (3098270715634615613956693778411773361453041 : Int) ∧ q11EdgeS001G024082P06LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (501210634642645627646546471232204808484561) (-988992478863838246418667044057362102446727) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3098270715634615613956693778411773361453041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3098270715634615613956693778411773361453041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3098270715634615613956693778411773361453041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3140339820302610453465949399970952050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3098270715634615613956693778411773361453041 : Int) * 1 * (3140339820302610453465949399970952050000000 : Int) = (3098270715634615613956693778411773361453041 : Int) * 1570169910151305226732974699985476025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P06LogArgument / pow2z (1 : Int)) = N3.frac (3098270715634615613956693778411773361453041) (3140339820302610453465949399970952050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3140339820302610453465949399970952050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140339820302610453465949399970952049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3098270715634615613956693778411773361453041 : Int) * 3 ≤ (4 : Int) * 3140339820302610453465949399970952050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3266547134306594971993716264648488115640877 rfl
  have hBridge42 : (q11EdgeS001G024082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3140339820302610453465949399970952050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140339820302610453465949399970952049999999 rfl
  have hInt45 : (2 : Int) * 3140339820302610453465949399970952050000000 ≤ (3098270715634615613956693778411773361453041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3014132506298625934938182535293415984359123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3098270715634615613956693778411773361453041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G024082P06LogDown_exact : rdn (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK) = q11EdgeS001G024082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogArgument = N3.frac (3098270715634615613956693778411773361453041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140339820302610453465949399970952050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3098270715634615613956693778411773361453041 : Int) * 1 * (3140339820302610453465949399970952050000000 : Int) = (3098270715634615613956693778411773361453041 : Int) * 1570169910151305226732974699985476025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK) = N3.frac (3098270715634615613956693778411773361453041) (3140339820302610453465949399970952050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140339820302610453465949399970952050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084782180518 : Int) * 3140339820302610453465949399970952050000000 ≤ (3098270715634615613956693778411773361453041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2758572235256639507157685994606160595266816 rfl
  have hInt18 : (3098270715634615613956693778411773361453041 : Int) * 1099511627776 < ((1084782180518 : Int)+1) * 3140339820302610453465949399970952050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381767585045970946308263405364791454733183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK)) = N3.frac (1084782180518) 1099511627776 := root129_rdn_cert (1084782180518 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P06LogDown = N3.frac (542391090259) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084782180518 : Int) * 549755813888 = (542391090259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK)) = q11EdgeS001G024082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P06LogUp_exact : rup (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK) = q11EdgeS001G024082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogArgument = N3.frac (3098270715634615613956693778411773361453041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140339820302610453465949399970952050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3098270715634615613956693778411773361453041 : Int) * 1 * (3140339820302610453465949399970952050000000 : Int) = (3098270715634615613956693778411773361453041 : Int) * 1570169910151305226732974699985476025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK) = N3.frac (3098270715634615613956693778411773361453041) (3140339820302610453465949399970952050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140339820302610453465949399970952050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084782180519 : Int)-1) * 3140339820302610453465949399970952050000000 < (3098270715634615613956693778411773361453041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2758572235256639507157685994606160595266815 rfl
  have hInt18 : (3098270715634615613956693778411773361453041 : Int) * 1099511627776 ≤ (1084782180519 : Int) * 3140339820302610453465949399970952050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381767585045970946308263405364791454733184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK)) = N3.frac (1084782180519) 1099511627776 := root129_rup_cert (1084782180519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P06LogUp = N3.frac (1084782180519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084782180519 : Int) * 1099511627776 = (1084782180519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P06LogArgument / pow2z q11EdgeS001G024082P06LogK)) = q11EdgeS001G024082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P06LogY_exact : logCoordinate q11EdgeS001G024082P06LogDown = q11EdgeS001G024082P06LogY := by
  have hBridge1 : q11EdgeS001G024082P06LogDown = N3.frac (542391090259) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542391090259 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7364723629 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P06LogDown - (1 : Rat)) = N3.frac (-7364723629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542391090259 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092146904147 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P06LogDown + (1 : Rat)) = N3.frac (1092146904147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7364723629 : Int) * 549755813888 * (1092146904147 : Int) = (-7364723629 : Int) * 549755813888 * (1092146904147 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P06LogDown - (1 : Rat)) / (q11EdgeS001G024082P06LogDown + (1 : Rat))) = N3.frac (-7364723629) (1092146904147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P06LogDown = ((q11EdgeS001G024082P06LogDown - (1 : Rat)) / (q11EdgeS001G024082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P06LogDown = N3.frac (-7364723629) (1092146904147) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt23 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7364723629 : Int) * 1092146904147 = (-7364723629 : Int) * 1092146904147 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P06LogDown = q11EdgeS001G024082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P06LogH0 : Rat := ((309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836 : Rat) / 309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955)
def q11EdgeS001G024082P06LogH1 : Rat := ((86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641 : Rat) / 259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995)
def q11EdgeS001G024082P06LogH2 : Rat := ((43558200640502296015605550603506776983852089669516480256064351251634395936 : Rat) / 217783929220623012231652925257094803948052672468339788964610097375076649555)
def q11EdgeS001G024082P06LogH3 : Rat := ((5216882159563701105569563975258596853681442565005 : Rat) / 36516883552192385671298037356356497882465066333279)
def q11EdgeS001G024082P06LogH4 : Rat := ((485967467222363867486684 : Rat) / 4373544487538880154591233)
def q11EdgeS001G024082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P06LogP1 : Rat := ((54239154131550929641 : Rat) / 1192784860237876405797609)
def q11EdgeS001G024082P06LogP2 : Rat := ((2941885840906138280588374517411332388881 : Rat) / 1422735722812690350829793663234668748667470116881)
def q11EdgeS001G024082P06LogP3 : Rat := ((159565399562335351015025572694246911008239963219748881721721 : Rat) / 1697017630290568926480412404600738732062748097155894459464494265260337529)
def q11EdgeS001G024082P06LogP4 : Rat := ((8654692300924016354310858306326120167516828829556859209797823425096550212432161 : Rat) / 2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161)
def q11EdgeS001G024082P06LogP5 : Rat := ((469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201 : Rat) / 2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049)
def q11EdgeS001G024082P06LogP6 : Rat := ((25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841 : Rat) / 2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841)
theorem q11EdgeS001G024082P06LogH6_exact : hsum (q11EdgeS001G024082P06LogY ^ 2) 6 0 = q11EdgeS001G024082P06LogH6 := by
  have hBridge1 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt2 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge6 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge8 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P06LogH5_exact : hsum (q11EdgeS001G024082P06LogY ^ 2) 5 1 = q11EdgeS001G024082P06LogH5 := by
  have hBridge1 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt2 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge6 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge8 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54239154131550929641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1192784860237876405797609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH6)) = q11EdgeS001G024082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 5 0 q11EdgeS001G024082P06LogH6 q11EdgeS001G024082P06LogH5 q11EdgeS001G024082P06LogH6_exact hBridge32
theorem q11EdgeS001G024082P06LogH4_exact : hsum (q11EdgeS001G024082P06LogY ^ 2) 4 2 = q11EdgeS001G024082P06LogH4 := by
  have hBridge1 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt2 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge6 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge8 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogH4 = N3.frac (485967467222363867486684) (4373544487538880154591233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13120633462616640463773699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54239154131550929641 : Int) * (1 : Int) * (13120633462616640463773699 : Int) = (54239154131550929641 : Int) * 1192784860237876405797609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH5) = N3.frac (54239154131550929641) (13120633462616640463773699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13120633462616640463773699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4373544487538880154591233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13120633462616640463773699 + (54239154131550929641 : Int) * 9) * (4373544487538880154591233 : Int) = (485967467222363867486684 : Int) * 9 * 13120633462616640463773699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH5)) = N3.frac (485967467222363867486684) (4373544487538880154591233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4373544487538880154591233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4373544487538880154591233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (485967467222363867486684 : Int) * 4373544487538880154591233 = (485967467222363867486684 : Int) * 4373544487538880154591233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH5)) = q11EdgeS001G024082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 4 1 q11EdgeS001G024082P06LogH5 q11EdgeS001G024082P06LogH4 q11EdgeS001G024082P06LogH5_exact hBridge32
theorem q11EdgeS001G024082P06LogH3_exact : hsum (q11EdgeS001G024082P06LogY ^ 2) 3 3 = q11EdgeS001G024082P06LogH3 := by
  have hBridge1 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt2 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge6 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge8 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogH3 = N3.frac (5216882159563701105569563975258596853681442565005) (36516883552192385671298037356356497882465066333279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P06LogH4 = N3.frac (485967467222363867486684) (4373544487538880154591233) := rfl
  have hInt19 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4373544487538880154591233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5216697650313197953042576765193785411780723761897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54239154131550929641 : Int) * (485967467222363867486684 : Int) * (5216697650313197953042576765193785411780723761897 : Int) = (26358464357593218141030009258777414388400444 : Int) * 1192784860237876405797609 * 4373544487538880154591233 := rfl
  have hBridge23 : ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH4) = N3.frac (26358464357593218141030009258777414388400444) (5216697650313197953042576765193785411780723761897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5216697650313197953042576765193785411780723761897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36516883552192385671298037356356497882465066333279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5216697650313197953042576765193785411780723761897 + (26358464357593218141030009258777414388400444 : Int) * 7) * (36516883552192385671298037356356497882465066333279 : Int) = (5216882159563701105569563975258596853681442565005 : Int) * 7 * 5216697650313197953042576765193785411780723761897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH4)) = N3.frac (5216882159563701105569563975258596853681442565005) (36516883552192385671298037356356497882465066333279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36516883552192385671298037356356497882465066333279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36516883552192385671298037356356497882465066333279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5216882159563701105569563975258596853681442565005 : Int) * 36516883552192385671298037356356497882465066333279 = (5216882159563701105569563975258596853681442565005 : Int) * 36516883552192385671298037356356497882465066333279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH4)) = q11EdgeS001G024082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 3 2 q11EdgeS001G024082P06LogH4 q11EdgeS001G024082P06LogH3 q11EdgeS001G024082P06LogH4_exact hBridge32
theorem q11EdgeS001G024082P06LogH2_exact : hsum (q11EdgeS001G024082P06LogY ^ 2) 2 4 = q11EdgeS001G024082P06LogH2 := by
  have hBridge1 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt2 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge6 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge8 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogH2 = N3.frac (43558200640502296015605550603506776983852089669516480256064351251634395936) (217783929220623012231652925257094803948052672468339788964610097375076649555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P06LogH3 = N3.frac (5216882159563701105569563975258596853681442565005) (36516883552192385671298037356356497882465066333279) := rfl
  have hInt19 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36516883552192385671298037356356497882465066333279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43556785844124602446330585051418960789610534493667957792922019475015329911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54239154131550929641 : Int) * (5216882159563701105569563975258596853681442565005 : Int) * (43556785844124602446330585051418960789610534493667957792922019475015329911 : Int) = (282959275538713854993110417563238848311035169704492628466355323813205 : Int) * 1192784860237876405797609 * 36516883552192385671298037356356497882465066333279 := rfl
  have hBridge23 : ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH3) = N3.frac (282959275538713854993110417563238848311035169704492628466355323813205) (43556785844124602446330585051418960789610534493667957792922019475015329911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43556785844124602446330585051418960789610534493667957792922019475015329911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217783929220623012231652925257094803948052672468339788964610097375076649555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43556785844124602446330585051418960789610534493667957792922019475015329911 + (282959275538713854993110417563238848311035169704492628466355323813205 : Int) * 5) * (217783929220623012231652925257094803948052672468339788964610097375076649555 : Int) = (43558200640502296015605550603506776983852089669516480256064351251634395936 : Int) * 5 * 43556785844124602446330585051418960789610534493667957792922019475015329911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH3)) = N3.frac (43558200640502296015605550603506776983852089669516480256064351251634395936) (217783929220623012231652925257094803948052672468339788964610097375076649555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217783929220623012231652925257094803948052672468339788964610097375076649555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217783929220623012231652925257094803948052672468339788964610097375076649555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43558200640502296015605550603506776983852089669516480256064351251634395936 : Int) * 217783929220623012231652925257094803948052672468339788964610097375076649555 = (43558200640502296015605550603506776983852089669516480256064351251634395936 : Int) * 217783929220623012231652925257094803948052672468339788964610097375076649555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH3)) = q11EdgeS001G024082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 2 3 q11EdgeS001G024082P06LogH3 q11EdgeS001G024082P06LogH2 q11EdgeS001G024082P06LogH3_exact hBridge32
theorem q11EdgeS001G024082P06LogH1_exact : hsum (q11EdgeS001G024082P06LogY ^ 2) 1 5 = q11EdgeS001G024082P06LogH1 := by
  have hBridge1 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt2 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge6 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge8 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogH1 = N3.frac (86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641) (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P06LogH2 = N3.frac (43558200640502296015605550603506776983852089669516480256064351251634395936) (217783929220623012231652925257094803948052672468339788964610097375076649555) := rfl
  have hInt19 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217783929220623012231652925257094803948052672468339788964610097375076649555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54239154131550929641 : Int) * (43558200640502296015605550603506776983852089669516480256064351251634395936 : Int) * (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) = (2362559958233224458691294540486277442321794111676117919412019218102977887941744850032272338976 : Int) * 1192784860237876405797609 * 217783929220623012231652925257094803948052672468339788964610097375076649555 := rfl
  have hBridge23 : ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH2) = N3.frac (2362559958233224458691294540486277442321794111676117919412019218102977887941744850032272338976) (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 + (2362559958233224458691294540486277442321794111676117919412019218102977887941744850032272338976 : Int) * 3) * (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) = (86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641 : Int) * 3 * 259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH2)) = N3.frac (86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641) (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641 : Int) * 259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 = (86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641 : Int) * 259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH2)) = q11EdgeS001G024082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 1 4 q11EdgeS001G024082P06LogH2 q11EdgeS001G024082P06LogH1 q11EdgeS001G024082P06LogH2_exact hBridge32
theorem q11EdgeS001G024082P06LogH0_exact : hsum (q11EdgeS001G024082P06LogY ^ 2) 0 6 = q11EdgeS001G024082P06LogH0 := by
  have hBridge1 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt2 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge6 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge8 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P06LogH0 = N3.frac (309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836) (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P06LogH1 = N3.frac (86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641) (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995) := rfl
  have hInt19 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54239154131550929641 : Int) * (86592153752450362251456390638888091265733430117946087975317908453977210262983475895791952655643641 : Int) * (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) = (4696685173962111401263781632033111565644348771686801129098332386265414139580776322490350016363111025096293718760062881 : Int) * 1192784860237876405797609 * 259769373577476387080993098033042814964873324971503235572195489304277321855286602452825761149913995 := rfl
  have hBridge23 : ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH1) = N3.frac (4696685173962111401263781632033111565644348771686801129098332386265414139580776322490350016363111025096293718760062881) (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 + (4696685173962111401263781632033111565644348771686801129098332386265414139580776322490350016363111025096293718760062881 : Int) * 1) * (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) = (309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836 : Int) * 1 * 309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH1)) = N3.frac (309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836) (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836 : Int) * 309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 = (309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836 : Int) * 309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P06LogY ^ 2) * q11EdgeS001G024082P06LogH1)) = q11EdgeS001G024082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 0 5 q11EdgeS001G024082P06LogH1 q11EdgeS001G024082P06LogH0 q11EdgeS001G024082P06LogH1_exact hBridge32
theorem q11EdgeS001G024082P06LogP0_exact : (q11EdgeS001G024082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P06LogP0 := by
  have hBridge1 : q11EdgeS001G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P06LogP1_exact : (q11EdgeS001G024082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P06LogP1 := by
  have hBridge1 : q11EdgeS001G024082P06LogP1 = N3.frac (54239154131550929641) (1192784860237876405797609) := rfl
  have hBridge2 : q11EdgeS001G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt4 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge8 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge10 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (54239154131550929641 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1 * 1192784860237876405797609 := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogP0 * (q11EdgeS001G024082P06LogY ^ 2)) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54239154131550929641 : Int) * 1192784860237876405797609 = (54239154131550929641 : Int) * 1192784860237876405797609 := rfl
  have hBridge19 : (q11EdgeS001G024082P06LogP0 * (q11EdgeS001G024082P06LogY ^ 2)) = q11EdgeS001G024082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 0 q11EdgeS001G024082P06LogP0 q11EdgeS001G024082P06LogP1 q11EdgeS001G024082P06LogP0_exact hBridge19
theorem q11EdgeS001G024082P06LogP2_exact : (q11EdgeS001G024082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P06LogP2 := by
  have hBridge1 : q11EdgeS001G024082P06LogP2 = N3.frac (2941885840906138280588374517411332388881) (1422735722812690350829793663234668748667470116881) := rfl
  have hBridge2 : q11EdgeS001G024082P06LogP1 = N3.frac (54239154131550929641) (1192784860237876405797609) := rfl
  have hBridge3 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt4 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge8 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge10 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge9.trans hBridge8
  have hInt11 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1422735722812690350829793663234668748667470116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54239154131550929641 : Int) * (54239154131550929641 : Int) * (1422735722812690350829793663234668748667470116881 : Int) = (2941885840906138280588374517411332388881 : Int) * 1192784860237876405797609 * 1192784860237876405797609 := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogP1 * (q11EdgeS001G024082P06LogY ^ 2)) = N3.frac (2941885840906138280588374517411332388881) (1422735722812690350829793663234668748667470116881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1422735722812690350829793663234668748667470116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1422735722812690350829793663234668748667470116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2941885840906138280588374517411332388881 : Int) * 1422735722812690350829793663234668748667470116881 = (2941885840906138280588374517411332388881 : Int) * 1422735722812690350829793663234668748667470116881 := rfl
  have hBridge19 : (q11EdgeS001G024082P06LogP1 * (q11EdgeS001G024082P06LogY ^ 2)) = q11EdgeS001G024082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 1 q11EdgeS001G024082P06LogP1 q11EdgeS001G024082P06LogP2 q11EdgeS001G024082P06LogP1_exact hBridge19
theorem q11EdgeS001G024082P06LogP3_exact : (q11EdgeS001G024082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P06LogP3 := by
  have hBridge1 : q11EdgeS001G024082P06LogP3 = N3.frac (159565399562335351015025572694246911008239963219748881721721) (1697017630290568926480412404600738732062748097155894459464494265260337529) := rfl
  have hBridge2 : q11EdgeS001G024082P06LogP2 = N3.frac (2941885840906138280588374517411332388881) (1422735722812690350829793663234668748667470116881) := rfl
  have hBridge3 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt4 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge8 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge10 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge9.trans hBridge8
  have hInt11 : (1422735722812690350829793663234668748667470116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1697017630290568926480412404600738732062748097155894459464494265260337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2941885840906138280588374517411332388881 : Int) * (54239154131550929641 : Int) * (1697017630290568926480412404600738732062748097155894459464494265260337529 : Int) = (159565399562335351015025572694246911008239963219748881721721 : Int) * 1422735722812690350829793663234668748667470116881 * 1192784860237876405797609 := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogP2 * (q11EdgeS001G024082P06LogY ^ 2)) = N3.frac (159565399562335351015025572694246911008239963219748881721721) (1697017630290568926480412404600738732062748097155894459464494265260337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1697017630290568926480412404600738732062748097155894459464494265260337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1697017630290568926480412404600738732062748097155894459464494265260337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159565399562335351015025572694246911008239963219748881721721 : Int) * 1697017630290568926480412404600738732062748097155894459464494265260337529 = (159565399562335351015025572694246911008239963219748881721721 : Int) * 1697017630290568926480412404600738732062748097155894459464494265260337529 := rfl
  have hBridge19 : (q11EdgeS001G024082P06LogP2 * (q11EdgeS001G024082P06LogY ^ 2)) = q11EdgeS001G024082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 2 q11EdgeS001G024082P06LogP2 q11EdgeS001G024082P06LogP3 q11EdgeS001G024082P06LogP2_exact hBridge19
theorem q11EdgeS001G024082P06LogP4_exact : (q11EdgeS001G024082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P06LogP4 := by
  have hBridge1 : q11EdgeS001G024082P06LogP4 = N3.frac (8654692300924016354310858306326120167516828829556859209797823425096550212432161) (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161) := rfl
  have hBridge2 : q11EdgeS001G024082P06LogP3 = N3.frac (159565399562335351015025572694246911008239963219748881721721) (1697017630290568926480412404600738732062748097155894459464494265260337529) := rfl
  have hBridge3 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt4 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge8 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge10 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge9.trans hBridge8
  have hInt11 : (1697017630290568926480412404600738732062748097155894459464494265260337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159565399562335351015025572694246911008239963219748881721721 : Int) * (54239154131550929641 : Int) * (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 : Int) = (8654692300924016354310858306326120167516828829556859209797823425096550212432161 : Int) * 1697017630290568926480412404600738732062748097155894459464494265260337529 * 1192784860237876405797609 := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogP3 * (q11EdgeS001G024082P06LogY ^ 2)) = N3.frac (8654692300924016354310858306326120167516828829556859209797823425096550212432161) (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8654692300924016354310858306326120167516828829556859209797823425096550212432161 : Int) * 2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 = (8654692300924016354310858306326120167516828829556859209797823425096550212432161 : Int) * 2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 := rfl
  have hBridge19 : (q11EdgeS001G024082P06LogP3 * (q11EdgeS001G024082P06LogY ^ 2)) = q11EdgeS001G024082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 3 q11EdgeS001G024082P06LogP3 q11EdgeS001G024082P06LogP4 q11EdgeS001G024082P06LogP3_exact hBridge19
theorem q11EdgeS001G024082P06LogP5_exact : (q11EdgeS001G024082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P06LogP5 := by
  have hBridge1 : q11EdgeS001G024082P06LogP5 = N3.frac (469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201) (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049) := rfl
  have hBridge2 : q11EdgeS001G024082P06LogP4 = N3.frac (8654692300924016354310858306326120167516828829556859209797823425096550212432161) (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161) := rfl
  have hBridge3 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt4 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge8 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge10 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge9.trans hBridge8
  have hInt11 : (2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8654692300924016354310858306326120167516828829556859209797823425096550212432161 : Int) * (54239154131550929641 : Int) * (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 : Int) = (469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201 : Int) * 2024176936967348470760985179478255701024986947829895342121003812760602507963272226905135801168161 * 1192784860237876405797609 := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogP4 * (q11EdgeS001G024082P06LogY ^ 2)) = N3.frac (469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201) (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201 : Int) * 2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 = (469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201 : Int) * 2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 := rfl
  have hBridge19 : (q11EdgeS001G024082P06LogP4 * (q11EdgeS001G024082P06LogY ^ 2)) = q11EdgeS001G024082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 4 q11EdgeS001G024082P06LogP4 q11EdgeS001G024082P06LogP5 q11EdgeS001G024082P06LogP4_exact hBridge19
theorem q11EdgeS001G024082P06LogP6_exact : (q11EdgeS001G024082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P06LogP6 := by
  have hBridge1 : q11EdgeS001G024082P06LogP6 = N3.frac (25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841) (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841) := rfl
  have hBridge2 : q11EdgeS001G024082P06LogP5 = N3.frac (469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201) (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049) := rfl
  have hBridge3 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hInt4 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge8 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge10 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge9.trans hBridge8
  have hInt11 : (2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (469423189670964883283344882262082654086278935835491721477017220735675579070658605659280815196584201 : Int) * (54239154131550929641 : Int) * (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 : Int) = (25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841 : Int) * 2414407604857331504732061999890506714559056782918159781226990505844765931881197528631389115023968332890715400375140727049 * 1192784860237876405797609 := rfl
  have hBridge15 : (q11EdgeS001G024082P06LogP5 * (q11EdgeS001G024082P06LogY ^ 2)) = N3.frac (25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841) (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841 : Int) * 2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 = (25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841 : Int) * 2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 := rfl
  have hBridge19 : (q11EdgeS001G024082P06LogP5 * (q11EdgeS001G024082P06LogY ^ 2)) = q11EdgeS001G024082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06LogY ^ 2) 5 q11EdgeS001G024082P06LogP5 q11EdgeS001G024082P06LogP6 q11EdgeS001G024082P06LogP5_exact hBridge19
def q11EdgeS001G024082P06LogPositive : QI := ⟨((747294387005 : Rat) / 1099511627776), ((747294387007 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P06LogPositive_exact : logPos q11EdgeS001G024082P06LogArgument q11EdgeS001G024082P06LogK = q11EdgeS001G024082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P06LogArgument q11EdgeS001G024082P06LogK q11EdgeS001G024082P06LogDown q11EdgeS001G024082P06LogUp q11EdgeS001G024082P06LogY q11EdgeS001G024082P06LogH0 q11EdgeS001G024082P06LogP6 q11EdgeS001G024082P06LogPositive
    q11EdgeS001G024082P06LogDown_exact q11EdgeS001G024082P06LogUp_exact q11EdgeS001G024082P06LogY_exact q11EdgeS001G024082P06LogH0_exact q11EdgeS001G024082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P06LogDown = N3.frac (542391090259) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082P06LogUp = N3.frac (1084782180519) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P06LogY = N3.frac (-7364723629) (1092146904147) := rfl
  have hBridge7 : q11EdgeS001G024082P06LogH0 = N3.frac (309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836) (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955) := rfl
  have hBridge8 : q11EdgeS001G024082P06LogP6 = N3.frac (25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841) (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542391090259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542391090258 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092146904147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092146904146 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7364723629 : Int) * 1 < (0 : Int) * 1092146904147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7364723628 rfl
  have hBridge16 : q11EdgeS001G024082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082P06LogY) = N3.frac (7364723629) (1092146904147) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7364723629) (1092146904147))
  have hInt18 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7364723629 : Int) * (309853672641864838552015887100913728146644598156602192058592879915797893338893263617350760111425632498666906008528486700836 : Int) * (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 : Int) = (-2281986664437972831108301549315495641172075849109138006207115135207036275461368923271629157373727028539202473681331821525259143253844 : Int) * 1092146904147 * 309848975956690876440614623319281695035078953807830505257463781583411627924753682841028269761409269387641809714809726637955 := rfl
  have hBridge22 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0) = N3.frac (-2281986664437972831108301549315495641172075849109138006207115135207036275461368923271629157373727028539202473681331821525259143253844) (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2281986664437972831108301549315495641172075849109138006207115135207036275461368923271629157373727028539202473681331821525259143253844 : Int) * (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 : Int) = (-4563973328875945662216603098630991282344151698218276012414230270414072550922737846543258314747454057078404947362663643050518286507688 : Int) * 1 * 338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) = N3.frac (-4563973328875945662216603098630991282344151698218276012414230270414072550922737846543258314747454057078404947362663643050518286507688) (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3145239835243631064704395711105153357635026609135764136779560822015356981850113034377816610627322949164809261851287556870208651245818029216973516065202662627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7364723629 : Int) * (25461116737487730629256268005514049109311076637567975578512169498795362030796853354705146065308285690592925809283201841 : Int) * (3145239835243631064704395711105153357635026609135764136779560822015356981850113034377816610627322949164809261851287556870208651245818029216973516065202662627 : Int) = (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989 : Int) * 1092146904147 * 2879868837517018082019297701592272787783283877103424363912638478275811809235846809139649522536937457043672080643345174941444425437317999005825841 := rfl
  have hBridge32 : ((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) = N3.frac (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989) (3145239835243631064704395711105153357635026609135764136779560822015356981850113034377816610627322949164809261851287556870208651245818029216973516065202662627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092146904147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7364723629 : Int) * (-7364723629 : Int) * (1192784860237876405797609 : Int) = (54239154131550929641 : Int) * 1092146904147 * 1092146904147 := rfl
  have hBridge37 : (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) = N3.frac (54239154131550929641) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082P06LogY ^ 2) = (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogY) := pow_two q11EdgeS001G024082P06LogY
  have hBridge39 : (q11EdgeS001G024082P06LogY ^ 2) = N3.frac (54239154131550929641) (1192784860237876405797609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1192784860237876405797609 - (54239154131550929641 : Int) * 1) * (1192784860237876405797609 : Int) = (1192730621083744854867968 : Int) * 1 * 1192784860237876405797609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2)) = N3.frac (1192730621083744854867968) (1192784860237876405797609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3145239835243631064704395711105153357635026609135764136779560822015356981850113034377816610627322949164809261851287556870208651245818029216973516065202662627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1192784860237876405797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3145096812680307741281430250331681777117326709482055094941193679823552724175884195959941430157923898171846912601266500138805144575454369494822065323852693504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1192730621083744854867968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989 : Int) * 1192784860237876405797609 * (3145096812680307741281430250331681777117326709482055094941193679823552724175884195959941430157923898171846912601266500138805144575454369494822065323852693504 : Int) = (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989 : Int) * 3145239835243631064704395711105153357635026609135764136779560822015356981850113034377816610627322949164809261851287556870208651245818029216973516065202662627 * (1192730621083744854867968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))) = N3.frac (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989) (3145096812680307741281430250331681777117326709482055094941193679823552724175884195959941430157923898171846912601266500138805144575454369494822065323852693504) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3145096812680307741281430250331681777117326709482055094941193679823552724175884195959941430157923898171846912601266500138805144575454369494822065323852693504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989 : Int) * (1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 : Int) = (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989 : Int) * 1 * 3145096812680307741281430250331681777117326709482055094941193679823552724175884195959941430157923898171846912601266500138805144575454369494822065323852693504 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2)))) = N3.frac (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989) (1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G024082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G024082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G024082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1084782180519 : Int) * 549755813888 - (542391090259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G024082P06LogUp - q11EdgeS001G024082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084782180518 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542391090259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1084782180518 : Int) = (1 : Int) * 1099511627776 * (542391090259 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082P06LogUp - q11EdgeS001G024082P06LogDown) / q11EdgeS001G024082P06LogDown) = N3.frac (1) (1084782180518) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4563973328875945662216603098630991282344151698218276012414230270414072550922737846543258314747454057078404947362663643050518286507688 : Int) * 1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 - (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989 : Int) * 338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385) * (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) = (-8165386114739779778558787231572012946236083117997935552844505848709371423682533771255360703000782813434368163654987925313478807215568187690853634519350787741 : Int) * 338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 * 1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) = N3.frac (-8165386114739779778558787231572012946236083117997935552844505848709371423682533771255360703000782813434368163654987925313478807215568187690853634519350787741) (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8165386114739779778558787231572012946236083117997935552844505848709371423682533771255360703000782813434368163654987925313478807215568187690853634519350787741 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520) * (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 : Int) = (39242505944491832645781347686441391740912249748998431556508228797345292566072368529083008611891691153960222827134489460395651344556913511561571716654439918025772885104707059 : Int) * 605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) + ((q11EdgeS001G024082P06LogK : Rat) * L2.lo)) = N3.frac (39242505944491832645781347686441391740912249748998431556508228797345292566072368529083008611891691153960222827134489460395651344556913511561571716654439918025772885104707059) (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4563973328875945662216603098630991282344151698218276012414230270414072550922737846543258314747454057078404947362663643050518286507688 : Int) * 1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 + (187514088057303279862870675676566019766809690024126738836763519371831289783819011600244907555072308794992303727871944151189000989 : Int) * 338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385) * (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) = (-8165386114739779778558787087186165142112557623587515281888670628265910105104944866947450786690689679893729231466409107907801035071494317229456638103820026211 : Int) * 338400599844218178255297359552050056364368059966937703483445876221302403088381188982365740374031107893542140940969911924805911957099385 * 1572548406340153870640715125165840888558663354741027547470596839911776362087942097979970715078961949085923456300633250069402572287727184747411032661926346752 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) = N3.frac (-8165386114739779778558787087186165142112557623587515281888670628265910105104944866947450786690689679893729231466409107907801035071494317229456638103820026211) (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084782180518 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8165386114739779778558787087186165142112557623587515281888670628265910105104944866947450786690689679893729231466409107907801035071494317229456638103820026211 : Int) * 1084782180518 + (1 : Int) * 605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520) * (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) = (-8165386114181666686996150375392808150868573674080986970618924345617303903854426641107781050654520831656689711688075305051114274788470264876228908082682249571 : Int) * 605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 * 1084782180518 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) + ((q11EdgeS001G024082P06LogUp - q11EdgeS001G024082P06LogDown) / q11EdgeS001G024082P06LogDown)) = N3.frac (-8165386114181666686996150375392808150868573674080986970618924345617303903854426641107781050654520831656689711688075305051114274788470264876228908082682249571) (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8165386114181666686996150375392808150868573674080986970618924345617303903854426641107781050654520831656689711688075305051114274788470264876228908082682249571 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520) * (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 : Int) = (39242505944545058457946423750801072301554891271129950618962516030189393816301659196951967423818544304280272797501188008775591860371012034138032051123991338647430566338574861 : Int) * 605431136440959240196675323188848742095085391575295605776179783366033899403857707722288725305400350398080530675743801276719990330774966127753247574841643499520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) + ((q11EdgeS001G024082P06LogUp - q11EdgeS001G024082P06LogDown) / q11EdgeS001G024082P06LogDown)) + ((q11EdgeS001G024082P06LogK : Rat) * L2.hi)) = N3.frac (39242505944545058457946423750801072301554891271129950618962516030189393816301659196951967423818544304280272797501188008775591860371012034138032051123991338647430566338574861) (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747294387005 : Int) * 57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 ≤ (39242505944491832645781347686441391740912249748998431556508228797345292566072368529083008611891691153960222827134489460395651344556913511561571716654439918025772885104707059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26650424071234702536889569231096629909302085198349483587301099849428230754591267992509892226377758356316572315920164532233401716504583473063153013927789221960282640727670784 rfl
  have hInt115 : (39242505944491832645781347686441391740912249748998431556508228797345292566072368529083008611891691153960222827134489460395651344556913511561571716654439918025772885104707059 : Int) * 1099511627776 < ((747294387005 : Int)+1) * 57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31087988446404385158868804333513731389743991726479580379085674534692128609332539888109988955854178136420294699512555773850276560585009091305404684783762778039717359272329215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) + ((q11EdgeS001G024082P06LogK : Rat) * L2.lo))) = N3.frac (747294387005) 1099511627776 := root129_rdn_cert (747294387005 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747294387007 : Int)-1) * 57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 < (39242505944545058457946423750801072301554891271129950618962516030189393816301659196951967423818544304280272797501188008775591860371012034138032051123991338647430566338574861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27434410926918021184099308042061329245528861788207180595186821144671946853112544475883361397857580151128989852812128474962259807495578681608479311468328154863997758142939135 rfl
  have hInt119 : (39242505944545058457946423750801072301554891271129950618962516030189393816301659196951967423818544304280272797501188008775591860371012034138032051123991338647430566338574861 : Int) * 1099511627776 ≤ (747294387007 : Int) * 57738412517639087695758373564610361299046076924829063966386774384120359363923807880619881182231936492736867015432720306083678277089592564368557698711552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30304001590721066511659065522549032053517215136621883371199953239448412510811263404736519784374356341607877162620591831121418469594013882760078387243223845136002241857060864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) + ((q11EdgeS001G024082P06LogUp - q11EdgeS001G024082P06LogDown) / q11EdgeS001G024082P06LogDown)) + ((q11EdgeS001G024082P06LogK : Rat) * L2.hi))) = N3.frac (747294387007) 1099511627776 := root129_rup_cert (747294387007 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082P06LogPositive.lo = N3.frac (747294387005) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G024082P06LogPositive.hi = N3.frac (747294387007) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747294387005 : Int) * 1099511627776 = (747294387005 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) + ((q11EdgeS001G024082P06LogK : Rat) * L2.lo))) = q11EdgeS001G024082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747294387007 : Int) * 1099511627776 = (747294387007 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082P06LogY * q11EdgeS001G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P06LogY) * q11EdgeS001G024082P06LogP6) / ((1 : Rat) - (q11EdgeS001G024082P06LogY ^ 2))))) + ((q11EdgeS001G024082P06LogUp - q11EdgeS001G024082P06LogDown) / q11EdgeS001G024082P06LogDown)) + ((q11EdgeS001G024082P06LogK : Rat) * L2.hi))) = q11EdgeS001G024082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082P06LogValue : QI := ⟨((747294387005 : Rat) / 1099511627776), ((747294387007 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P06LogValue_exact : logI q11EdgeS001G024082P06LogArgument = q11EdgeS001G024082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P06LogArgument q11EdgeS001G024082P06LogK q11EdgeS001G024082P06LogPositive q11EdgeS001G024082P06LogValue q11EdgeS001G024082P06LogK_exact q11EdgeS001G024082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P06LogArgument = N3.frac (3098270715634615613956693778411773361453041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (3098270715634615613956693778411773361453041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098270715634615613956693778411773361453040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P06LogPositive.lo = N3.frac (747294387005) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082P06LogPositive.hi = N3.frac (747294387007) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G024082P06LogValue.lo = N3.frac (747294387005) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082P06LogValue.hi = N3.frac (747294387007) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747294387005 : Int) * 1099511627776 = (747294387005 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082P06LogPositive.lo = q11EdgeS001G024082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747294387007 : Int) * 1099511627776 = (747294387007 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G024082P06LogPositive.hi = q11EdgeS001G024082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P06AtanMagnitude : Rat := ((1754475547600122355929 : Rat) / 141726033275000000000)
def q11EdgeS001G024082P06AtanReduced : Rat := ((141726033275000000000 : Rat) / 1754475547600122355929)
def q11EdgeS001G024082P06AtanRatio : Rat := ((141726033275000000000 : Rat) / 1754475547600122355929)
def q11EdgeS001G024082P06AtanDown : Rat := ((88818235031 : Rat) / 1099511627776)
def q11EdgeS001G024082P06AtanUp : Rat := ((11102279379 : Rat) / 137438953472)
def q11EdgeS001G024082P06AtanIndex : Nat := 0
theorem q11EdgeS001G024082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P06AtanArgument = q11EdgeS001G024082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P06AtanArgument = N3.frac (1754475547600122355929) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (1754475547600122355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754475547600122355929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P06AtanMagnitude = N3.frac (1754475547600122355929) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1754475547600122355929 : Int) * 141726033275000000000 = (1754475547600122355929 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082P06AtanArgument = q11EdgeS001G024082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P06AtanMagnitude = q11EdgeS001G024082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P06AtanMagnitude = N3.frac (1754475547600122355929) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (1754475547600122355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612749514325122355928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (1754475547600122355929 : Int) = (141726033275000000000 : Int) * 1 * (1754475547600122355929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P06AtanMagnitude) = N3.frac (141726033275000000000) (1754475547600122355929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P06AtanReduced = N3.frac (141726033275000000000) (1754475547600122355929) := rfl
  have hInt14 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 1754475547600122355929 = (141726033275000000000 : Int) * 1754475547600122355929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P06AtanMagnitude) = q11EdgeS001G024082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P06AtanIndex_exact : atIdx q11EdgeS001G024082P06AtanReduced = q11EdgeS001G024082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P06AtanReduced = N3.frac (141726033275000000000) (1754475547600122355929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1754475547600122355929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1754475547600122355928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 1754475547600122355929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620667281400122355928 rfl
  have hBridge13 : q11EdgeS001G024082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P06AtanIndex]
theorem q11EdgeS001G024082P06AtanRatio_exact : (q11EdgeS001G024082P06AtanReduced - (q11EdgeS001G024082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P06AtanReduced * ((q11EdgeS001G024082P06AtanIndex : Rat) / 4)) = q11EdgeS001G024082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P06AtanReduced = N3.frac (141726033275000000000) (1754475547600122355929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 1754475547600122355929) * (1754475547600122355929 : Int) = (141726033275000000000 : Int) * 1754475547600122355929 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P06AtanReduced - ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (1754475547600122355929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1754475547600122355929 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P06AtanReduced * ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P06AtanReduced * ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (1754475547600122355929 : Int) = (141726033275000000000 : Int) * 1754475547600122355929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P06AtanReduced - ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P06AtanReduced * ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (1754475547600122355929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P06AtanRatio = N3.frac (141726033275000000000) (1754475547600122355929) := rfl
  have hInt35 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1754475547600122355929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 1754475547600122355929 = (141726033275000000000 : Int) * 1754475547600122355929 := rfl
  have hBridge38 : ((q11EdgeS001G024082P06AtanReduced - ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P06AtanReduced * ((q11EdgeS001G024082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P06AtanDown_exact : rdn q11EdgeS001G024082P06AtanRatio = q11EdgeS001G024082P06AtanDown := by
  have hBridge1 : q11EdgeS001G024082P06AtanRatio = N3.frac (141726033275000000000) (1754475547600122355929) := rfl
  have hInt2 : 0 < (1754475547600122355929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88818235031 : Int) * 1754475547600122355929 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1540694833140641651201 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((88818235031 : Int)+1) * 1754475547600122355929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213780714459480704727 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P06AtanRatio) = N3.frac (88818235031) 1099511627776 := root129_rdn_cert (88818235031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88818235031 : Int) * 1099511627776 = (88818235031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P06AtanRatio) = q11EdgeS001G024082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P06AtanUp_exact : rup q11EdgeS001G024082P06AtanRatio = q11EdgeS001G024082P06AtanUp := by
  have hBridge1 : q11EdgeS001G024082P06AtanRatio = N3.frac (141726033275000000000) (1754475547600122355929) := rfl
  have hInt2 : 0 < (1754475547600122355929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88818235032 : Int)-1) * 1754475547600122355929 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540694833140641651200 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (88818235032 : Int) * 1754475547600122355929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213780714459480704728 rfl
  have hBridge5 : (rup q11EdgeS001G024082P06AtanRatio) = N3.frac (88818235032) 1099511627776 := root129_rup_cert (88818235032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P06AtanUp = N3.frac (11102279379) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88818235032 : Int) * 137438953472 = (11102279379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P06AtanRatio) = q11EdgeS001G024082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P06AtanH0 : Rat := ((8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G024082P06AtanH1 : Rat := ((2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G024082P06AtanH2 : Rat := ((1218746813984472008480675925180147532855978831584499993357309934294752019893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G024082P06AtanH3 : Rat := ((143958246941629240237685515518933354625879271410975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G024082P06AtanH4 : Rat := ((13227185905894723321629287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P06AtanP1 : Rat := ((7888678874021955570961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082P06AtanP2 : Rat := ((62231254377440308773613779202924223506463521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082P06AtanP3 : Rat := ((490922381711199708739919801210229709211990169372257338077473413681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082P06AtanP4 : Rat := ((3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082P06AtanP5 : Rat := ((30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082P06AtanP6 : Rat := ((241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082P06AtanH6_exact : hsum (-q11EdgeS001G024082P06AtanDown ^ 2) 6 0 = q11EdgeS001G024082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge8 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (-7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P06AtanH5_exact : hsum (-q11EdgeS001G024082P06AtanDown ^ 2) 5 1 = q11EdgeS001G024082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge8 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (-7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7888678874021955570961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH6)) = q11EdgeS001G024082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P06AtanDown ^ 2) 5 0 q11EdgeS001G024082P06AtanH6 q11EdgeS001G024082P06AtanH5 q11EdgeS001G024082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9c56093eb6f8c3fd : q11EdgeS001G024082P06AtanH4 = N3.frac (13227185905894723321629287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanH4_exact : hsum (-q11EdgeS001G024082P06AtanDown ^ 2) 4 2 = q11EdgeS001G024082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge8 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (-7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P06AtanH4 = N3.frac (13227185905894723321629287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c56093eb6f8c3fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7888678874021955570961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7888678874021955570961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH5) = N3.frac (-7888678874021955570961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7888678874021955570961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227185905894723321629287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH5)) = N3.frac (13227185905894723321629287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13227185905894723321629287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227185905894723321629287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH5)) = q11EdgeS001G024082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P06AtanDown ^ 2) 4 1 q11EdgeS001G024082P06AtanH5 q11EdgeS001G024082P06AtanH4 q11EdgeS001G024082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65954a5a267cfca4 : q11EdgeS001G024082P06AtanH3 = N3.frac (143958246941629240237685515518933354625879271410975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanH3_exact : hsum (-q11EdgeS001G024082P06AtanDown ^ 2) 3 3 = q11EdgeS001G024082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge8 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (-7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P06AtanH3 = N3.frac (143958246941629240237685515518933354625879271410975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65954a5a267cfca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P06AtanH4 = N3.frac (13227185905894723321629287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c56093eb6f8c3fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7888678874021955570961 : Int) * (13227185905894723321629287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-104345022018592666354183274282666331436864334807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH4) = N3.frac (-104345022018592666354183274282666331436864334807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-104345022018592666354183274282666331436864334807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143958246941629240237685515518933354625879271410975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH4)) = N3.frac (143958246941629240237685515518933354625879271410975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143958246941629240237685515518933354625879271410975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143958246941629240237685515518933354625879271410975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH4)) = q11EdgeS001G024082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P06AtanDown ^ 2) 3 2 q11EdgeS001G024082P06AtanH4 q11EdgeS001G024082P06AtanH3 q11EdgeS001G024082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_abf18f415a2d999a : q11EdgeS001G024082P06AtanH2 = N3.frac (1218746813984472008480675925180147532855978831584499993357309934294752019893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanH2_exact : hsum (-q11EdgeS001G024082P06AtanDown ^ 2) 2 4 = q11EdgeS001G024082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge8 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (-7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P06AtanH2 = N3.frac (1218746813984472008480675925180147532855978831584499993357309934294752019893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_abf18f415a2d999a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P06AtanH3 = N3.frac (143958246941629240237685515518933354625879271410975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65954a5a267cfca4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7888678874021955570961 : Int) * (143958246941629240237685515518933354625879271410975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1135640381389666384109848566938999722493501790060788924192632640206696975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH3) = N3.frac (-1135640381389666384109848566938999722493501790060788924192632640206696975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1135640381389666384109848566938999722493501790060788924192632640206696975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218746813984472008480675925180147532855978831584499993357309934294752019893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH3)) = N3.frac (1218746813984472008480675925180147532855978831584499993357309934294752019893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218746813984472008480675925180147532855978831584499993357309934294752019893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218746813984472008480675925180147532855978831584499993357309934294752019893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH3)) = q11EdgeS001G024082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P06AtanDown ^ 2) 2 3 q11EdgeS001G024082P06AtanH3 q11EdgeS001G024082P06AtanH2 q11EdgeS001G024082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4de468e28288311 : q11EdgeS001G024082P06AtanH1 = N3.frac (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanH1_exact : hsum (-q11EdgeS001G024082P06AtanDown ^ 2) 1 5 = q11EdgeS001G024082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge8 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (-7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P06AtanH1 = N3.frac (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4de468e28288311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P06AtanH2 = N3.frac (1218746813984472008480675925180147532855978831584499993357309934294752019893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_abf18f415a2d999a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7888678874021955570961 : Int) * (1218746813984472008480675925180147532855978831584499993357309934294752019893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9614302244260870379503785750543350160716718149177917565680918569813198795289215515944658845127173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH2) = N3.frac (-9614302244260870379503785750543350160716718149177917565680918569813198795289215515944658845127173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9614302244260870379503785750543350160716718149177917565680918569813198795289215515944658845127173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH2)) = N3.frac (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH2)) = q11EdgeS001G024082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P06AtanDown ^ 2) 1 4 q11EdgeS001G024082P06AtanH2 q11EdgeS001G024082P06AtanH1 q11EdgeS001G024082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bbc7b6e37f1466f5 : q11EdgeS001G024082P06AtanH0 = N3.frac (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanH0_exact : hsum (-q11EdgeS001G024082P06AtanDown ^ 2) 0 6 = q11EdgeS001G024082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge8 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (-7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P06AtanH0 = N3.frac (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbc7b6e37f1466f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P06AtanH1 = N3.frac (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4de468e28288311
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7888678874021955570961 : Int) * (2457450724244390274786746284875289342205407005172756031723152138464850584481350619760576551566618107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19386039612296675907480568826477939455693033346466127053550461030514028031247246805703909799316626531624965077567025990827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH1) = N3.frac (-19386039612296675907480568826477939455693033346466127053550461030514028031247246805703909799316626531624965077567025990827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19386039612296675907480568826477939455693033346466127053550461030514028031247246805703909799316626531624965077567025990827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH1)) = N3.frac (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P06AtanDown ^ 2)) * q11EdgeS001G024082P06AtanH1)) = q11EdgeS001G024082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P06AtanDown ^ 2) 0 5 q11EdgeS001G024082P06AtanH1 q11EdgeS001G024082P06AtanH0 q11EdgeS001G024082P06AtanH1_exact hBridge33
theorem q11EdgeS001G024082P06AtanP0_exact : (q11EdgeS001G024082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84c5bd9bc39b4761 : q11EdgeS001G024082P06AtanP1 = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanP1_exact : (q11EdgeS001G024082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P06AtanP1 = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84c5bd9bc39b4761
  have hBridge2 : q11EdgeS001G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge10 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7888678874021955570961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06AtanP0 * (q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7888678874021955570961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7888678874021955570961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P06AtanP0 * (q11EdgeS001G024082P06AtanDown ^ 2)) = q11EdgeS001G024082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06AtanDown ^ 2) 0 q11EdgeS001G024082P06AtanP0 q11EdgeS001G024082P06AtanP1 q11EdgeS001G024082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5faf7f5b76a5672b : q11EdgeS001G024082P06AtanP2 = N3.frac (62231254377440308773613779202924223506463521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanP2_exact : (q11EdgeS001G024082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P06AtanP2 = N3.frac (62231254377440308773613779202924223506463521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5faf7f5b76a5672b
  have hBridge2 : q11EdgeS001G024082P06AtanP1 = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84c5bd9bc39b4761
  have hBridge3 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge10 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7888678874021955570961 : Int) * (7888678874021955570961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62231254377440308773613779202924223506463521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06AtanP1 * (q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (62231254377440308773613779202924223506463521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62231254377440308773613779202924223506463521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62231254377440308773613779202924223506463521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P06AtanP1 * (q11EdgeS001G024082P06AtanDown ^ 2)) = q11EdgeS001G024082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06AtanDown ^ 2) 1 q11EdgeS001G024082P06AtanP1 q11EdgeS001G024082P06AtanP2 q11EdgeS001G024082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e2958b5c666a6786 : q11EdgeS001G024082P06AtanP3 = N3.frac (490922381711199708739919801210229709211990169372257338077473413681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanP3_exact : (q11EdgeS001G024082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P06AtanP3 = N3.frac (490922381711199708739919801210229709211990169372257338077473413681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2958b5c666a6786
  have hBridge2 : q11EdgeS001G024082P06AtanP2 = N3.frac (62231254377440308773613779202924223506463521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5faf7f5b76a5672b
  have hBridge3 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge10 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62231254377440308773613779202924223506463521 : Int) * (7888678874021955570961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (490922381711199708739919801210229709211990169372257338077473413681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06AtanP2 * (q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (490922381711199708739919801210229709211990169372257338077473413681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (490922381711199708739919801210229709211990169372257338077473413681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (490922381711199708739919801210229709211990169372257338077473413681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P06AtanP2 * (q11EdgeS001G024082P06AtanDown ^ 2)) = q11EdgeS001G024082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06AtanDown ^ 2) 2 q11EdgeS001G024082P06AtanP2 q11EdgeS001G024082P06AtanP3 q11EdgeS001G024082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87d2570d5d63ddf2 : q11EdgeS001G024082P06AtanP4 = N3.frac (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanP4_exact : (q11EdgeS001G024082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P06AtanP4 = N3.frac (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87d2570d5d63ddf2
  have hBridge2 : q11EdgeS001G024082P06AtanP3 = N3.frac (490922381711199708739919801210229709211990169372257338077473413681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2958b5c666a6786
  have hBridge3 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge10 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (490922381711199708739919801210229709211990169372257338077473413681 : Int) * (7888678874021955570961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06AtanP3 * (q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P06AtanP3 * (q11EdgeS001G024082P06AtanDown ^ 2)) = q11EdgeS001G024082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06AtanDown ^ 2) 3 q11EdgeS001G024082P06AtanP3 q11EdgeS001G024082P06AtanP4 q11EdgeS001G024082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_24795c3314860c85 : q11EdgeS001G024082P06AtanP5 = N3.frac (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanP5_exact : (q11EdgeS001G024082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P06AtanP5 = N3.frac (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24795c3314860c85
  have hBridge2 : q11EdgeS001G024082P06AtanP4 = N3.frac (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87d2570d5d63ddf2
  have hBridge3 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge10 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3872729021389683592719561870075100580836710248682322550138927298612880210043664103717441 : Int) * (7888678874021955570961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06AtanP4 * (q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P06AtanP4 * (q11EdgeS001G024082P06AtanDown ^ 2)) = q11EdgeS001G024082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06AtanDown ^ 2) 4 q11EdgeS001G024082P06AtanP4 q11EdgeS001G024082P06AtanP5 q11EdgeS001G024082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40c1cd1dbc9cf860 : q11EdgeS001G024082P06AtanP6 = N3.frac (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanP6_exact : (q11EdgeS001G024082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P06AtanP6 = N3.frac (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_40c1cd1dbc9cf860
  have hBridge2 : q11EdgeS001G024082P06AtanP5 = N3.frac (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24795c3314860c85
  have hBridge3 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88818235031 : Int) * (88818235031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7888678874021955570961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P06AtanDown ^ 2) = (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanDown) := pow_two q11EdgeS001G024082P06AtanDown
  have hBridge10 : (q11EdgeS001G024082P06AtanDown ^ 2) = N3.frac (7888678874021955570961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30550715615848519056273073215950670509082949115641296947153502235085183315977250760868127934179050739768830801 : Int) * (7888678874021955570961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P06AtanP5 * (q11EdgeS001G024082P06AtanDown ^ 2)) = N3.frac (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P06AtanP5 * (q11EdgeS001G024082P06AtanDown ^ 2)) = q11EdgeS001G024082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P06AtanDown ^ 2) 5 q11EdgeS001G024082P06AtanP5 q11EdgeS001G024082P06AtanP6 q11EdgeS001G024082P06AtanP5_exact hBridge19
def q11EdgeS001G024082P06AtanSeries : QI := ⟨((12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Rat) / (45045 * 2 ^ 520)), ((12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082P06AtanShifted : QI := ⟨((12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Rat) / (45045 * 2 ^ 520)), ((12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082P06AtanPositive : QI := ⟨((4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G024082P06AtanValue : QI := ⟨((1638483028657 : Rat) / 1099511627776), ((1638483028659 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_97012258e217a7dd : q11EdgeS001G024082P06AtanSeries.lo = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3c86c29bc8068ce : q11EdgeS001G024082P06AtanSeries.hi = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanSeries_exact : atser q11EdgeS001G024082P06AtanRatio = q11EdgeS001G024082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P06AtanRatio q11EdgeS001G024082P06AtanDown q11EdgeS001G024082P06AtanUp q11EdgeS001G024082P06AtanH0 q11EdgeS001G024082P06AtanP6 q11EdgeS001G024082P06AtanSeries
    q11EdgeS001G024082P06AtanDown_exact q11EdgeS001G024082P06AtanUp_exact q11EdgeS001G024082P06AtanH0_exact q11EdgeS001G024082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P06AtanDown = N3.frac (88818235031) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082P06AtanUp = N3.frac (11102279379) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G024082P06AtanH0 = N3.frac (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbc7b6e37f1466f5
  have hBridge7 : q11EdgeS001G024082P06AtanP6 = N3.frac (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_40c1cd1dbc9cf860
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (88818235031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88818235031 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (88818235031 : Int) * (8928109787958841587250279362163958205096737538806793344904684209382829982257107492586017239316360959393779525808003038557013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (792978953529499965850892405409087208617542936813062254607190888401798608820025333146735969145818321455069357202610944059318935727322403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanH0) = N3.frac (792978953529499965850892405409087208617542936813062254607190888401798608820025333146735969145818321455069357202610944059318935727322403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (88818235031 : Int) * (241004784864996870268020902830092058482323839225614182873314142207173568600449089588034458548429471529010541669325812183387357969761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21405619625734883628544496510783929509649635911394857529769030380452899110165688971180019504681235898190781224862799069819061633872363488897591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanP6) = N3.frac (21405619625734883628544496510783929509649635911394857529769030380452899110165688971180019504681235898190781224862799069819061633872363488897591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21405619625734883628544496510783929509649635911394857529769030380452899110165688971180019504681235898190781224862799069819061633872363488897591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21405619625734883628544496510783929509649635911394857529769030380452899110165688971180019504681235898190781224862799069819061633872363488897591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanP6) / (13 : Rat)) = N3.frac (21405619625734883628544496510783929509649635911394857529769030380452899110165688971180019504681235898190781224862799069819061633872363488897591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((792978953529499965850892405409087208617542936813062254607190888401798608820025333146735969145818321455069357202610944059318935727322403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21405619625734883628544496510783929509649635911394857529769030380452899110165688971180019504681235898190781224862799069819061633872363488897591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanH0) - ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanP6) / (13 : Rat))) = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((792978953529499965850892405409087208617542936813062254607190888401798608820025333146735969145818321455069357202610944059318935727322403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21405619625734883628544496510783929509649635911394857529769030380452899110165688971180019504681235898190781224862799069819061633872363488897591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12462485507326496096843558405253497959439782830136443559968667377624660696627541806671157551095921688982530509963668058691611482603332756967060373808404744544879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanH0) + ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanP6) / (13 : Rat))) = N3.frac (12462485507326496096843558405253497959439782830136443559968667377624660696627541806671157551095921688982530509963668058691611482603332756967060373808404744544879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11102279379 : Int) * 1099511627776 - (88818235031 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082P06AtanUp - q11EdgeS001G024082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12462485507326496096843558405253497959439782830136443559968667377624660696627541806671157551095921688982530509963668058691611482603332756967060373808404744544879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanH0) + ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P06AtanUp - q11EdgeS001G024082P06AtanDown)) = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P06AtanSeries.lo = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97012258e217a7dd
  have hBridge52 : q11EdgeS001G024082P06AtanSeries.hi = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3c86c29bc8068ce
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanH0) - ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanP6) / (13 : Rat))) = q11EdgeS001G024082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanH0) + ((q11EdgeS001G024082P06AtanDown * q11EdgeS001G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P06AtanUp - q11EdgeS001G024082P06AtanDown)) = q11EdgeS001G024082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_42f082216a9f693e : q11EdgeS001G024082P06AtanShifted.lo = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_616430a3c2b02435 : q11EdgeS001G024082P06AtanShifted.hi = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanShifted_exact : atanS q11EdgeS001G024082P06AtanReduced = q11EdgeS001G024082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P06AtanReduced q11EdgeS001G024082P06AtanRatio q11EdgeS001G024082P06AtanIndex q11EdgeS001G024082P06AtanSeries q11EdgeS001G024082P06AtanShifted
    q11EdgeS001G024082P06AtanIndex_exact q11EdgeS001G024082P06AtanRatio_exact q11EdgeS001G024082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P06AtanSeries.lo = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97012258e217a7dd
  have hBridge5 : q11EdgeS001G024082P06AtanSeries.hi = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3c86c29bc8068ce
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P06AtanSeries.lo) = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P06AtanSeries.hi) = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P06AtanShifted.lo = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42f082216a9f693e
  have hBridge17 : q11EdgeS001G024082P06AtanShifted.hi = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616430a3c2b02435
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P06AtanSeries.lo) = q11EdgeS001G024082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P06AtanSeries.hi) = q11EdgeS001G024082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7ba42fab552d0b6e : q11EdgeS001G024082P06AtanPositive.lo = N3.frac (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26e9818cacd0e8e7 : q11EdgeS001G024082P06AtanPositive.hi = N3.frac (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P06AtanPositive_exact : atanP q11EdgeS001G024082P06AtanMagnitude = q11EdgeS001G024082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P06AtanMagnitude q11EdgeS001G024082P06AtanReduced q11EdgeS001G024082P06AtanShifted q11EdgeS001G024082P06AtanPositive
    q11EdgeS001G024082P06AtanReduced_exact q11EdgeS001G024082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P06AtanMagnitude = N3.frac (1754475547600122355929) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (1754475547600122355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612749514325122355928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P06AtanShifted.lo = N3.frac (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42f082216a9f693e
  have hBridge24 : q11EdgeS001G024082P06AtanShifted.hi = N3.frac (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616430a3c2b02435
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12462485507467115260292542275316082006655816006378889163305011003115111421873866676646293893454240877395025505804562462803975243931658211031533914620026585522799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P06AtanShifted.hi) = N3.frac (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12462485507326347755899552062509952146078963097504941687991801411261979397247005268080324102871351411447363068998893596577723183405778910869937638329426684239249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P06AtanShifted.lo) = N3.frac (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P06AtanPositive.lo = N3.frac (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba42fab552d0b6e
  have hBridge46 : q11EdgeS001G024082P06AtanPositive.hi = N3.frac (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e9818cacd0e8e7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P06AtanShifted.hi) = q11EdgeS001G024082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P06AtanShifted.lo) = q11EdgeS001G024082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P06AtanValue_exact : atanI q11EdgeS001G024082P06AtanArgument = q11EdgeS001G024082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P06AtanArgument q11EdgeS001G024082P06AtanMagnitude q11EdgeS001G024082P06AtanPositive q11EdgeS001G024082P06AtanValue
    q11EdgeS001G024082P06AtanMagnitude_exact q11EdgeS001G024082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P06AtanArgument = N3.frac (1754475547600122355929) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (1754475547600122355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754475547600122355929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P06AtanPositive.lo = N3.frac (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ba42fab552d0b6e
  have hBridge10 : q11EdgeS001G024082P06AtanPositive.hi = N3.frac (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26e9818cacd0e8e7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1638483028657 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1048989114976728270683677402602088075728922371957563284416213829797376382842652772035394222626001773849670056139481764311481931532559948606342942965092726720112748749737951232 rfl
  have hInt13 : (4394571548750969410479370369796939821568995540936202031332633617527304661346243105396479072736727331492040841849721633919506642424914974321450396221970650695403851164446780557 : Int) * 1099511627776 < ((1638483028657 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1900008483676905940011205195269896000503050447322633784429283363720430554338318534458943803550405281327563757591037103660721894889628201995400727540176111679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P06AtanPositive.lo) = N3.frac (1638483028657) 1099511627776 := root129_rdn_cert (1638483028657 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1638483028659 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1052100066263061917672665783510842881302320736780687970823298732424168794095106153853707978842011481835238076675587502257922263701284645716020172585129469625878453218101428223 rfl
  have hInt17 : (4394571548753654337564599332491252644809375870308808325373179345726128971745151633244980311985446699627823354215819216112855199732968037490687565033086258754998835080937968499 : Int) * 1099511627776 ≤ (1638483028659 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1896897532390572293022216814361141194929652082499509098022198461093638143085865152640630047334395573341995737054931365714281562720903504885723497920139368774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G024082P06AtanPositive.hi) = N3.frac (1638483028659) 1099511627776 := root129_rup_cert (1638483028659 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P06AtanValue.lo = N3.frac (1638483028657) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G024082P06AtanValue.hi = N3.frac (1638483028659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638483028657 : Int) * 1099511627776 = (1638483028657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P06AtanPositive.lo) = q11EdgeS001G024082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638483028659 : Int) * 1099511627776 = (1638483028659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P06AtanPositive.hi) = q11EdgeS001G024082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P06 : EV := ⟨⟨((-207749869013 : Rat) / 274877906944), ((-830999476049 : Rat) / 1099511627776)⟩, ⟨((747294387005 : Rat) / 2199023255552), ((747294387007 : Rat) / 2199023255552)⟩, ⟨((1638483028657 : Rat) / 1099511627776), ((1638483028659 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G024082P06AtU_exact : edge q11EdgeS001G024082P06U q11EdgeS001G024082Y = q11EdgeS001G024082P06 := by
  refine q11Edge082_exact q11EdgeS001G024082P06U q11EdgeS001G024082Y q11EdgeS001G024082P06LogArgument q11EdgeS001G024082P06AtanArgument q11EdgeS001G024082P06LogValue q11EdgeS001G024082P06AtanValue q11EdgeS001G024082P06
    q11EdgeS001G024082P06LogArgument_exact q11EdgeS001G024082P06AtanArgument_exact q11EdgeS001G024082P06LogValue_exact q11EdgeS001G024082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P06U = N3.frac (1754475547600122355929) (1253064208311491605000) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (1253064208311491605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253064208311491604999 rfl
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (1754475547600122355929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754475547600122355929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P06LogValue.lo = N3.frac (747294387005) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082P06LogValue.hi = N3.frac (747294387007) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747294387005 : Int) * (2199023255552 : Int) = (747294387005 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.lo) = N3.frac (747294387005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747294387007 : Int) * (2199023255552 : Int) = (747294387007 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.hi) = N3.frac (747294387007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P06AtanValue.lo = N3.frac (1638483028657) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G024082P06AtanValue.hi = N3.frac (1638483028659) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747294387005 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451728868547 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451728868547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1754475547600122355929 : Int) * (-1451728868547 : Int) * (2755517334776825766120217640960000 : Int) = (-2547022801610903868971567187065163 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2547022801610903868971567187065163) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (1638483028657 : Int) * (4305495835588790259562840064 : Int) = (725674063249889876755234375 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.lo) = N3.frac (725674063249889876755234375) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2547022801610903868971567187065163 : Int) * 4305495835588790259562840064 + (725674063249889876755234375 : Int) * 2755517334776825766120217640960000) * (2755517334776825766120217640960000 : Int) = (-2082591401130974347848217187065163 : Int) * 2755517334776825766120217640960000 * 4305495835588790259562840064 := rfl
  have hBridge57 : ((q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.lo)) = N3.frac (-2082591401130974347848217187065163) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747294387007 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451728868545 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451728868545) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (551103466955365153224043528192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1754475547600122355929 : Int) * (-1451728868545 : Int) * (551103466955365153224043528192000 : Int) = (-509404560321478983575273388470661 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.hi) - (1 : Rat))) = N3.frac (-509404560321478983575273388470661) (551103466955365153224043528192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (1638483028659 : Int) * (4305495835588790259562840064 : Int) = (725674063250775664463203125 : Int) * 250612841662298321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.hi) = N3.frac (725674063250775664463203125) (4305495835588790259562840064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (551103466955365153224043528192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305495835588790259562840064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (551103466955365153224043528192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-509404560321478983575273388470661 : Int) * 4305495835588790259562840064 + (725674063250775664463203125 : Int) * 551103466955365153224043528192000) * (551103466955365153224043528192000 : Int) = (-416518280225379698523983388470661 : Int) * 551103466955365153224043528192000 * 4305495835588790259562840064 := rfl
  have hBridge77 : ((q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.hi)) = N3.frac (-416518280225379698523983388470661) (551103466955365153224043528192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755517334776825766120217640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-830999476052 : Int) * 2755517334776825766120217640960000 ≤ (-2082591401130974347848217187065163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1927517422101030152370191977152512 rfl
  have hInt80 : (-2082591401130974347848217187065163 : Int) * 1099511627776 < ((-830999476052 : Int)+1) * 2755517334776825766120217640960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827999912675795613750025663807487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.lo))) = N3.frac (-830999476052) 1099511627776 := root129_rdn_cert (-830999476052 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (551103466955365153224043528192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-830999476049 : Int)-1) * 551103466955365153224043528192000 < (-416518280225379698523983388470661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179586593839020156984776472920063 rfl
  have hInt84 : (-416518280225379698523983388470661 : Int) * 1099511627776 ≤ (-830999476049 : Int) * 551103466955365153224043528192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371516873116344996239267055271936 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.hi))) = N3.frac (-830999476049) 1099511627776 := root129_rup_cert (-830999476049 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P06.g.lo = N3.frac (-207749869013) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-830999476052 : Int) * 274877906944 = (-207749869013 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.lo))) = q11EdgeS001G024082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P06.g.hi = N3.frac (-830999476049) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-830999476049 : Int) * 1099511627776 = (-830999476049 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P06AtanValue.hi))) = q11EdgeS001G024082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P06.l.lo = N3.frac (747294387005) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747294387005 : Int) * 2199023255552 = (747294387005 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.lo) = q11EdgeS001G024082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P06.l.hi = N3.frac (747294387007) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747294387007 : Int) * 2199023255552 = (747294387007 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P06LogValue.hi) = q11EdgeS001G024082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P06.a.lo = N3.frac (1638483028657) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1638483028657 : Int) * 1099511627776 = (1638483028657 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G024082P06AtanValue.lo = q11EdgeS001G024082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P06.a.hi = N3.frac (1638483028659) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1638483028659 : Int) * 1099511627776 = (1638483028659 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G024082P06AtanValue.hi = q11EdgeS001G024082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P06_exact : edge (q11EdgeS001G024082X - pinnedEdge 6) q11EdgeS001G024082Y = q11EdgeS001G024082P06 := by
  rw [q11EdgeS001G024082P06U_exact]
  exact q11EdgeS001G024082P06AtU_exact

end Li2Lean.P0.Q11Data
end
