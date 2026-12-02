/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082P01U : Rat := ((4845317285637796629287 : Rat) / 2943988412723159502500)
def q11EdgeS004G024082P01LogArgument : Rat := ((29297898686404227157455486191919858906128369 : Rat) / 8667067774248228135298329726056047506250000)
def q11EdgeS004G024082P01AtanArgument : Rat := ((4845317285637796629287 : Rat) / 2412633226975000000000)
theorem q11EdgeS004G024082P01U_exact : q11EdgeS004G024082X - pinnedEdge 1 = q11EdgeS004G024082P01U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (12 : Int) * 5887976825446319005000) * (2943988412723159502500 : Int) = (4845317285637796629287 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 1) = N3.frac (4845317285637796629287) (2943988412723159502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P01U = N3.frac (4845317285637796629287) (2943988412723159502500) := rfl
  have hInt9 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4845317285637796629287 : Int) * 2943988412723159502500 = (4845317285637796629287 : Int) * 2943988412723159502500 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 1) = q11EdgeS004G024082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P01LogArgument_exact : q11EdgeS004G024082P01U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P01LogArgument := by
  have hBridge1 : q11EdgeS004G024082P01U = N3.frac (4845317285637796629287) (2943988412723159502500) := rfl
  have hInt2 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4845317285637796629287 : Int) * (4845317285637796629287 : Int) * (8667067774248228135298329726056047506250000 : Int) = (23477099598500425289804861191919858906128369 : Int) * 2943988412723159502500 * 2943988412723159502500 := rfl
  have hBridge6 : (q11EdgeS004G024082P01U * q11EdgeS004G024082P01U) = N3.frac (23477099598500425289804861191919858906128369) (8667067774248228135298329726056047506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01U ^ 2) = (q11EdgeS004G024082P01U * q11EdgeS004G024082P01U) := pow_two q11EdgeS004G024082P01U
  have hBridge8 : (q11EdgeS004G024082P01U ^ 2) = N3.frac (23477099598500425289804861191919858906128369) (8667067774248228135298329726056047506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23477099598500425289804861191919858906128369 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 8667067774248228135298329726056047506250000) * (8667067774248228135298329726056047506250000 : Int) = (29297898686404227157455486191919858906128369 : Int) * 8667067774248228135298329726056047506250000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P01U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (29297898686404227157455486191919858906128369) (8667067774248228135298329726056047506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P01LogArgument = N3.frac (29297898686404227157455486191919858906128369) (8667067774248228135298329726056047506250000) := rfl
  have hInt23 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29297898686404227157455486191919858906128369 : Int) * 8667067774248228135298329726056047506250000 = (29297898686404227157455486191919858906128369 : Int) * 8667067774248228135298329726056047506250000 := rfl
  have hBridge26 : ((q11EdgeS004G024082P01U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P01AtanArgument_exact : q11EdgeS004G024082P01U / q11EdgeS004G024082Y = q11EdgeS004G024082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P01U = N3.frac (4845317285637796629287) (2943988412723159502500) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4845317285637796629287 : Int) * 1177595365089263801 * (2412633226975000000000 : Int) = (4845317285637796629287 : Int) * 2943988412723159502500 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P01U / q11EdgeS004G024082Y) = N3.frac (4845317285637796629287) (2412633226975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P01AtanArgument = N3.frac (4845317285637796629287) (2412633226975000000000) := rfl
  have hInt10 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4845317285637796629287 : Int) * 2412633226975000000000 = (4845317285637796629287 : Int) * 2412633226975000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P01U / q11EdgeS004G024082Y) = q11EdgeS004G024082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P01LogK : Int := 2
def q11EdgeS004G024082P01LogDown : Rat := ((116148639865 : Rat) / 137438953472)
def q11EdgeS004G024082P01LogUp : Rat := ((929189118921 : Rat) / 1099511627776)
def q11EdgeS004G024082P01LogY : Rat := ((-21290313607 : Rat) / 253587593337)
theorem q11EdgeS004G024082P01LogK_exact : logRed q11EdgeS004G024082P01LogArgument = q11EdgeS004G024082P01LogK := by
  have hBridge1 : q11EdgeS004G024082P01LogArgument = N3.frac (29297898686404227157455486191919858906128369) (8667067774248228135298329726056047506250000) := rfl
  have hInt2 : (8667067774248228135298329726056047506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3261000505501352122849017339936940714951729 : Int) * 29297898686404227157455486191919858906128369 + (-11023389330168086639672574773192478204628978 : Int) * 8667067774248228135298329726056047506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P01LogArgument.num = (29297898686404227157455486191919858906128369 : Int) ∧ q11EdgeS004G024082P01LogArgument.den = (8667067774248228135298329726056047506250000 : Nat) := N3.canonical hInt2 (3261000505501352122849017339936940714951729) (-11023389330168086639672574773192478204628978) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 29297898686404227157455486191919858906128369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (29297898686404227157455486191919858906128369 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 29297898686404227157455486191919858906128369 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8667067774248228135298329726056047506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8667067774248228135298329726056047506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8667067774248228135298329726056047506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29297898686404227157455486191919858906128369 : Int) * 1 * (34668271096992912541193318904224190025000000 : Int) = (29297898686404227157455486191919858906128369 : Int) * 8667067774248228135298329726056047506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P01LogArgument / pow2z (2 : Int)) = N3.frac (29297898686404227157455486191919858906128369) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (29297898686404227157455486191919858906128369 : Int) * 3 ≤ (4 : Int) * 34668271096992912541193318904224190025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50779388328758968692406817041137183381614893 rfl
  have hBridge42 : (q11EdgeS004G024082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt45 : (2 : Int) * 34668271096992912541193318904224190025000000 ≤ (29297898686404227157455486191919858906128369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18557153865226856389979820767311196668385107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29297898686404227157455486191919858906128369 : Int) - (Nat.log2 8667067774248228135298329726056047506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G024082P01LogDown_exact : rdn (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK) = q11EdgeS004G024082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogArgument = N3.frac (29297898686404227157455486191919858906128369) (8667067774248228135298329726056047506250000) := rfl
  have hInt10 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29297898686404227157455486191919858906128369 : Int) * 1 * (34668271096992912541193318904224190025000000 : Int) = (29297898686404227157455486191919858906128369 : Int) * 8667067774248228135298329726056047506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK) = N3.frac (29297898686404227157455486191919858906128369) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34668271096992912541193318904224190025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (929189118920 : Int) * 34668271096992912541193318904224190025000000 ≤ (29297898686404227157455486191919858906128369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10097696585108879132640608937051008201977344 rfl
  have hInt18 : (29297898686404227157455486191919858906128369 : Int) * 1099511627776 < ((929189118920 : Int)+1) * 34668271096992912541193318904224190025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24570574511884033408552709967173181823022655 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK)) = N3.frac (929189118920) 1099511627776 := root129_rdn_cert (929189118920 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P01LogDown = N3.frac (116148639865) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (929189118920 : Int) * 137438953472 = (116148639865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK)) = q11EdgeS004G024082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P01LogUp_exact : rup (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK) = q11EdgeS004G024082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogArgument = N3.frac (29297898686404227157455486191919858906128369) (8667067774248228135298329726056047506250000) := rfl
  have hInt10 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29297898686404227157455486191919858906128369 : Int) * 1 * (34668271096992912541193318904224190025000000 : Int) = (29297898686404227157455486191919858906128369 : Int) * 8667067774248228135298329726056047506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK) = N3.frac (29297898686404227157455486191919858906128369) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34668271096992912541193318904224190025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((929189118921 : Int)-1) * 34668271096992912541193318904224190025000000 < (29297898686404227157455486191919858906128369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10097696585108879132640608937051008201977343 rfl
  have hInt18 : (29297898686404227157455486191919858906128369 : Int) * 1099511627776 ≤ (929189118921 : Int) * 34668271096992912541193318904224190025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24570574511884033408552709967173181823022656 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK)) = N3.frac (929189118921) 1099511627776 := root129_rup_cert (929189118921 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P01LogUp = N3.frac (929189118921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (929189118921 : Int) * 1099511627776 = (929189118921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P01LogArgument / pow2z q11EdgeS004G024082P01LogK)) = q11EdgeS004G024082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P01LogY_exact : logCoordinate q11EdgeS004G024082P01LogDown = q11EdgeS004G024082P01LogY := by
  have hBridge1 : q11EdgeS004G024082P01LogDown = N3.frac (116148639865) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((116148639865 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-21290313607 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P01LogDown - (1 : Rat)) = N3.frac (-21290313607) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((116148639865 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (253587593337 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P01LogDown + (1 : Rat)) = N3.frac (253587593337) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21290313607 : Int) * 137438953472 * (253587593337 : Int) = (-21290313607 : Int) * 137438953472 * (253587593337 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P01LogDown - (1 : Rat)) / (q11EdgeS004G024082P01LogDown + (1 : Rat))) = N3.frac (-21290313607) (253587593337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P01LogDown = ((q11EdgeS004G024082P01LogDown - (1 : Rat)) / (q11EdgeS004G024082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P01LogDown = N3.frac (-21290313607) (253587593337) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt23 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21290313607 : Int) * 253587593337 = (-21290313607 : Int) * 253587593337 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P01LogDown = q11EdgeS004G024082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P01LogH0 : Rat := ((15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604 : Rat) / 15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995)
def q11EdgeS004G024082P01LogH1 : Rat := ((81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841 : Rat) / 243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355)
def q11EdgeS004G024082P01LogH2 : Rat := ((762233546378641535807866191158438437297269051615252942357134065939744 : Rat) / 3791970741578472428547756874408525341609056799541778834430609606441795)
def q11EdgeS004G024082P01LogH3 : Rat := ((1694060903948803024976576107937855535041027573 : Rat) / 11793398380986356565155442929121062264927725911)
def q11EdgeS004G024082P01LogH4 : Rat := ((8783368389139854801300 : Rat) / 78597038048774283861251)
def q11EdgeS004G024082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P01LogP1 : Rat := ((453277453484409350449 : Rat) / 64306667494451686795569)
def q11EdgeS004G024082P01LogP2 : Rat := ((205460449837310882396466671596422096501601 : Rat) / 4135347484241969185184376092029463391598033761)
def q11EdgeS004G024082P01LogP3 : Rat := ((93130589494017504190504061367165100695865737341024335698568849 : Rat) / 265930415643165598885167365218260218762193593734098775401627167205009)
def q11EdgeS004G024082P01LogP4 : Rat := ((42213996447350141400617990499022502594675430376532503021544306475907055802995563201 : Rat) / 17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121)
def q11EdgeS004G024082P01LogP5 : Rat := ((19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249 : Rat) / 1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849)
def q11EdgeS004G024082P01LogP6 : Rat := ((8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801 : Rat) / 70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081)
theorem q11EdgeS004G024082P01LogH6_exact : hsum (q11EdgeS004G024082P01LogY ^ 2) 6 0 = q11EdgeS004G024082P01LogH6 := by
  have hBridge1 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt2 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge6 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge8 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P01LogH5_exact : hsum (q11EdgeS004G024082P01LogY ^ 2) 5 1 = q11EdgeS004G024082P01LogH5 := by
  have hBridge1 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt2 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge6 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge8 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453277453484409350449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 64306667494451686795569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH6)) = q11EdgeS004G024082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 5 0 q11EdgeS004G024082P01LogH6 q11EdgeS004G024082P01LogH5 q11EdgeS004G024082P01LogH6_exact hBridge32
theorem q11EdgeS004G024082P01LogH4_exact : hsum (q11EdgeS004G024082P01LogY ^ 2) 4 2 = q11EdgeS004G024082P01LogH4 := by
  have hBridge1 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt2 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge6 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge8 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogH4 = N3.frac (8783368389139854801300) (78597038048774283861251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (707373342438968554751259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453277453484409350449 : Int) * (1 : Int) * (707373342438968554751259 : Int) = (453277453484409350449 : Int) * 64306667494451686795569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH5) = N3.frac (453277453484409350449) (707373342438968554751259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (707373342438968554751259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78597038048774283861251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 707373342438968554751259 + (453277453484409350449 : Int) * 9) * (78597038048774283861251 : Int) = (8783368389139854801300 : Int) * 9 * 707373342438968554751259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH5)) = N3.frac (8783368389139854801300) (78597038048774283861251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78597038048774283861251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78597038048774283861251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8783368389139854801300 : Int) * 78597038048774283861251 = (8783368389139854801300 : Int) * 78597038048774283861251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH5)) = q11EdgeS004G024082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 4 1 q11EdgeS004G024082P01LogH5 q11EdgeS004G024082P01LogH4 q11EdgeS004G024082P01LogH5_exact hBridge32
theorem q11EdgeS004G024082P01LogH3_exact : hsum (q11EdgeS004G024082P01LogY ^ 2) 3 3 = q11EdgeS004G024082P01LogH3 := by
  have hBridge1 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt2 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge6 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge8 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogH3 = N3.frac (1694060903948803024976576107937855535041027573) (11793398380986356565155442929121062264927725911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P01LogH4 = N3.frac (8783368389139854801300) (78597038048774283861251) := rfl
  have hInt19 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78597038048774283861251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1684771197283765223593634704160151752132532273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453277453484409350449 : Int) * (8783368389139854801300 : Int) * (1684771197283765223593634704160151752132532273 : Int) = (1327100952148257340420200539671968986927900 : Int) * 64306667494451686795569 * 78597038048774283861251 := rfl
  have hBridge23 : ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH4) = N3.frac (1327100952148257340420200539671968986927900) (1684771197283765223593634704160151752132532273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1684771197283765223593634704160151752132532273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11793398380986356565155442929121062264927725911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1684771197283765223593634704160151752132532273 + (1327100952148257340420200539671968986927900 : Int) * 7) * (11793398380986356565155442929121062264927725911 : Int) = (1694060903948803024976576107937855535041027573 : Int) * 7 * 1684771197283765223593634704160151752132532273 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH4)) = N3.frac (1694060903948803024976576107937855535041027573) (11793398380986356565155442929121062264927725911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11793398380986356565155442929121062264927725911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11793398380986356565155442929121062264927725911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1694060903948803024976576107937855535041027573 : Int) * 11793398380986356565155442929121062264927725911 = (1694060903948803024976576107937855535041027573 : Int) * 11793398380986356565155442929121062264927725911 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH4)) = q11EdgeS004G024082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 3 2 q11EdgeS004G024082P01LogH4 q11EdgeS004G024082P01LogH3 q11EdgeS004G024082P01LogH4_exact hBridge32
theorem q11EdgeS004G024082P01LogH2_exact : hsum (q11EdgeS004G024082P01LogY ^ 2) 2 4 = q11EdgeS004G024082P01LogH2 := by
  have hBridge1 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt2 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge6 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge8 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogH2 = N3.frac (762233546378641535807866191158438437297269051615252942357134065939744) (3791970741578472428547756874408525341609056799541778834430609606441795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P01LogH3 = N3.frac (1694060903948803024976576107937855535041027573) (11793398380986356565155442929121062264927725911) := rfl
  have hInt19 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11793398380986356565155442929121062264927725911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (758394148315694485709551374881705068321811359908355766886121921288359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453277453484409350449 : Int) * (1694060903948803024976576107937855535041027573 : Int) * (758394148315694485709551374881705068321811359908355766886121921288359 : Int) = (767879612589410019662963255346673795091538341379435094202428930277 : Int) * 64306667494451686795569 * 11793398380986356565155442929121062264927725911 := rfl
  have hBridge23 : ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH3) = N3.frac (767879612589410019662963255346673795091538341379435094202428930277) (758394148315694485709551374881705068321811359908355766886121921288359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (758394148315694485709551374881705068321811359908355766886121921288359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3791970741578472428547756874408525341609056799541778834430609606441795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 758394148315694485709551374881705068321811359908355766886121921288359 + (767879612589410019662963255346673795091538341379435094202428930277 : Int) * 5) * (3791970741578472428547756874408525341609056799541778834430609606441795 : Int) = (762233546378641535807866191158438437297269051615252942357134065939744 : Int) * 5 * 758394148315694485709551374881705068321811359908355766886121921288359 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH3)) = N3.frac (762233546378641535807866191158438437297269051615252942357134065939744) (3791970741578472428547756874408525341609056799541778834430609606441795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3791970741578472428547756874408525341609056799541778834430609606441795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3791970741578472428547756874408525341609056799541778834430609606441795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (762233546378641535807866191158438437297269051615252942357134065939744 : Int) * 3791970741578472428547756874408525341609056799541778834430609606441795 = (762233546378641535807866191158438437297269051615252942357134065939744 : Int) * 3791970741578472428547756874408525341609056799541778834430609606441795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH3)) = q11EdgeS004G024082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 2 3 q11EdgeS004G024082P01LogH3 q11EdgeS004G024082P01LogH2 q11EdgeS004G024082P01LogH3_exact hBridge32
theorem q11EdgeS004G024082P01LogH1_exact : hsum (q11EdgeS004G024082P01LogY ^ 2) 1 5 = q11EdgeS004G024082P01LogH1 := by
  have hBridge1 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt2 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge6 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge8 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogH1 = N3.frac (81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841) (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P01LogH2 = N3.frac (762233546378641535807866191158438437297269051615252942357134065939744) (3791970741578472428547756874408525341609056799541778834430609606441795) := rfl
  have hInt19 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3791970741578472428547756874408525341609056799541778834430609606441795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453277453484409350449 : Int) * (762233546378641535807866191158438437297269051615252942357134065939744 : Int) * (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) = (345503280862901066042713347060808330439173149828212106076932477856756563655113725813345056 : Int) * 64306667494451686795569 * 3791970741578472428547756874408525341609056799541778834430609606441795 := rfl
  have hBridge23 : ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH2) = N3.frac (345503280862901066042713347060808330439173149828212106076932477856756563655113725813345056) (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 + (345503280862901066042713347060808330439173149828212106076932477856756563655113725813345056 : Int) * 3) * (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) = (81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841 : Int) * 3 * 243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH2)) = N3.frac (81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841) (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841 : Int) * 243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 = (81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841 : Int) * 243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH2)) = q11EdgeS004G024082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 1 4 q11EdgeS004G024082P01LogH2 q11EdgeS004G024082P01LogH1 q11EdgeS004G024082P01LogH2_exact hBridge32
theorem q11EdgeS004G024082P01LogH0_exact : hsum (q11EdgeS004G024082P01LogY ^ 2) 0 6 = q11EdgeS004G024082P01LogH0 := by
  have hBridge1 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt2 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge6 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge8 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P01LogH0 = N3.frac (15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604) (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P01LogH1 = N3.frac (81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841) (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355) := rfl
  have hInt19 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (453277453484409350449 : Int) * (81628503823321637827450133155842978557309458663447915104460141693335683693432664593700813841 : Int) * (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) = (37000360344777604509393997478993303932351301687760165148954542221269138999052032524085023044829518702761478764609 : Int) * 64306667494451686795569 * 243849001627376210284222259426346510680610856540859108995149627646436781389332652603662406355 := rfl
  have hBridge23 : ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH1) = N3.frac (37000360344777604509393997478993303932351301687760165148954542221269138999052032524085023044829518702761478764609) (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 + (37000360344777604509393997478993303932351301687760165148954542221269138999052032524085023044829518702761478764609 : Int) * 1) * (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) = (15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604 : Int) * 1 * 15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH1)) = N3.frac (15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604) (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604 : Int) * 15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 = (15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604 : Int) * 15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P01LogY ^ 2) * q11EdgeS004G024082P01LogH1)) = q11EdgeS004G024082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 0 5 q11EdgeS004G024082P01LogH1 q11EdgeS004G024082P01LogH0 q11EdgeS004G024082P01LogH1_exact hBridge32
theorem q11EdgeS004G024082P01LogP0_exact : (q11EdgeS004G024082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P01LogP0 := by
  have hBridge1 : q11EdgeS004G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P01LogP1_exact : (q11EdgeS004G024082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P01LogP1 := by
  have hBridge1 : q11EdgeS004G024082P01LogP1 = N3.frac (453277453484409350449) (64306667494451686795569) := rfl
  have hBridge2 : q11EdgeS004G024082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt4 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge8 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge10 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (453277453484409350449 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 1 * 64306667494451686795569 := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogP0 * (q11EdgeS004G024082P01LogY ^ 2)) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (453277453484409350449 : Int) * 64306667494451686795569 = (453277453484409350449 : Int) * 64306667494451686795569 := rfl
  have hBridge19 : (q11EdgeS004G024082P01LogP0 * (q11EdgeS004G024082P01LogY ^ 2)) = q11EdgeS004G024082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 0 q11EdgeS004G024082P01LogP0 q11EdgeS004G024082P01LogP1 q11EdgeS004G024082P01LogP0_exact hBridge19
theorem q11EdgeS004G024082P01LogP2_exact : (q11EdgeS004G024082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P01LogP2 := by
  have hBridge1 : q11EdgeS004G024082P01LogP2 = N3.frac (205460449837310882396466671596422096501601) (4135347484241969185184376092029463391598033761) := rfl
  have hBridge2 : q11EdgeS004G024082P01LogP1 = N3.frac (453277453484409350449) (64306667494451686795569) := rfl
  have hBridge3 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt4 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge8 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge10 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge9.trans hBridge8
  have hInt11 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4135347484241969185184376092029463391598033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (453277453484409350449 : Int) * (453277453484409350449 : Int) * (4135347484241969185184376092029463391598033761 : Int) = (205460449837310882396466671596422096501601 : Int) * 64306667494451686795569 * 64306667494451686795569 := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogP1 * (q11EdgeS004G024082P01LogY ^ 2)) = N3.frac (205460449837310882396466671596422096501601) (4135347484241969185184376092029463391598033761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4135347484241969185184376092029463391598033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4135347484241969185184376092029463391598033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205460449837310882396466671596422096501601 : Int) * 4135347484241969185184376092029463391598033761 = (205460449837310882396466671596422096501601 : Int) * 4135347484241969185184376092029463391598033761 := rfl
  have hBridge19 : (q11EdgeS004G024082P01LogP1 * (q11EdgeS004G024082P01LogY ^ 2)) = q11EdgeS004G024082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 1 q11EdgeS004G024082P01LogP1 q11EdgeS004G024082P01LogP2 q11EdgeS004G024082P01LogP1_exact hBridge19
theorem q11EdgeS004G024082P01LogP3_exact : (q11EdgeS004G024082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P01LogP3 := by
  have hBridge1 : q11EdgeS004G024082P01LogP3 = N3.frac (93130589494017504190504061367165100695865737341024335698568849) (265930415643165598885167365218260218762193593734098775401627167205009) := rfl
  have hBridge2 : q11EdgeS004G024082P01LogP2 = N3.frac (205460449837310882396466671596422096501601) (4135347484241969185184376092029463391598033761) := rfl
  have hBridge3 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt4 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge8 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge10 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge9.trans hBridge8
  have hInt11 : (4135347484241969185184376092029463391598033761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (265930415643165598885167365218260218762193593734098775401627167205009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205460449837310882396466671596422096501601 : Int) * (453277453484409350449 : Int) * (265930415643165598885167365218260218762193593734098775401627167205009 : Int) = (93130589494017504190504061367165100695865737341024335698568849 : Int) * 4135347484241969185184376092029463391598033761 * 64306667494451686795569 := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogP2 * (q11EdgeS004G024082P01LogY ^ 2)) = N3.frac (93130589494017504190504061367165100695865737341024335698568849) (265930415643165598885167365218260218762193593734098775401627167205009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265930415643165598885167365218260218762193593734098775401627167205009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (265930415643165598885167365218260218762193593734098775401627167205009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93130589494017504190504061367165100695865737341024335698568849 : Int) * 265930415643165598885167365218260218762193593734098775401627167205009 = (93130589494017504190504061367165100695865737341024335698568849 : Int) * 265930415643165598885167365218260218762193593734098775401627167205009 := rfl
  have hBridge19 : (q11EdgeS004G024082P01LogP2 * (q11EdgeS004G024082P01LogY ^ 2)) = q11EdgeS004G024082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 2 q11EdgeS004G024082P01LogP2 q11EdgeS004G024082P01LogP3 q11EdgeS004G024082P01LogP2_exact hBridge19
theorem q11EdgeS004G024082P01LogP4_exact : (q11EdgeS004G024082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P01LogP4 := by
  have hBridge1 : q11EdgeS004G024082P01LogP4 = N3.frac (42213996447350141400617990499022502594675430376532503021544306475907055802995563201) (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121) := rfl
  have hBridge2 : q11EdgeS004G024082P01LogP3 = N3.frac (93130589494017504190504061367165100695865737341024335698568849) (265930415643165598885167365218260218762193593734098775401627167205009) := rfl
  have hBridge3 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt4 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge8 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge10 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge9.trans hBridge8
  have hInt11 : (265930415643165598885167365218260218762193593734098775401627167205009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93130589494017504190504061367165100695865737341024335698568849 : Int) * (453277453484409350449 : Int) * (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 : Int) = (42213996447350141400617990499022502594675430376532503021544306475907055802995563201 : Int) * 265930415643165598885167365218260218762193593734098775401627167205009 * 64306667494451686795569 := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogP3 * (q11EdgeS004G024082P01LogY ^ 2)) = N3.frac (42213996447350141400617990499022502594675430376532503021544306475907055802995563201) (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42213996447350141400617990499022502594675430376532503021544306475907055802995563201 : Int) * 17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 = (42213996447350141400617990499022502594675430376532503021544306475907055802995563201 : Int) * 17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 := rfl
  have hBridge19 : (q11EdgeS004G024082P01LogP3 * (q11EdgeS004G024082P01LogY ^ 2)) = q11EdgeS004G024082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 3 q11EdgeS004G024082P01LogP3 q11EdgeS004G024082P01LogP4 q11EdgeS004G024082P01LogP3_exact hBridge19
theorem q11EdgeS004G024082P01LogP5_exact : (q11EdgeS004G024082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P01LogP5 := by
  have hBridge1 : q11EdgeS004G024082P01LogP5 = N3.frac (19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249) (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849) := rfl
  have hBridge2 : q11EdgeS004G024082P01LogP4 = N3.frac (42213996447350141400617990499022502594675430376532503021544306475907055802995563201) (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121) := rfl
  have hBridge3 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt4 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge8 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge10 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge9.trans hBridge8
  have hInt11 : (17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42213996447350141400617990499022502594675430376532503021544306475907055802995563201 : Int) * (453277453484409350449 : Int) * (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 : Int) = (19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249 : Int) * 17101098815426383578374028583146378671107774354813495955503999860918943110420731481295805121 * 64306667494451686795569 := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogP4 * (q11EdgeS004G024082P01LogY ^ 2)) = N3.frac (19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249) (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249 : Int) * 1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 = (19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249 : Int) * 1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 := rfl
  have hBridge19 : (q11EdgeS004G024082P01LogP4 * (q11EdgeS004G024082P01LogY ^ 2)) = q11EdgeS004G024082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 4 q11EdgeS004G024082P01LogP4 q11EdgeS004G024082P01LogP5 q11EdgeS004G024082P01LogP4_exact hBridge19
theorem q11EdgeS004G024082P01LogP6_exact : (q11EdgeS004G024082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P01LogP6 := by
  have hBridge1 : q11EdgeS004G024082P01LogP6 = N3.frac (8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801) (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081) := rfl
  have hBridge2 : q11EdgeS004G024082P01LogP5 = N3.frac (19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249) (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849) := rfl
  have hBridge3 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hInt4 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge8 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge10 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge9.trans hBridge8
  have hInt11 : (1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19134652811054775292179250982516782830615514294074626295996040647652963471979019827674883931625337227249 : Int) * (453277453484409350449 : Int) * (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 : Int) = (8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801 : Int) * 1099714675313386067134049310244580114071195831134991181956078762661912663393268804901143570107340937648906390308849 * 64306667494451686795569 := rfl
  have hBridge15 : (q11EdgeS004G024082P01LogP5 * (q11EdgeS004G024082P01LogY ^ 2)) = N3.frac (8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801) (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801 : Int) * 70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 = (8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801 : Int) * 70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 := rfl
  have hBridge19 : (q11EdgeS004G024082P01LogP5 * (q11EdgeS004G024082P01LogY ^ 2)) = q11EdgeS004G024082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01LogY ^ 2) 5 q11EdgeS004G024082P01LogP5 q11EdgeS004G024082P01LogP6 q11EdgeS004G024082P01LogP5_exact hBridge19
def q11EdgeS004G024082P01LogPositive : QI := ⟨((1339188962797 : Rat) / 1099511627776), ((1339188962799 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P01LogPositive_exact : logPos q11EdgeS004G024082P01LogArgument q11EdgeS004G024082P01LogK = q11EdgeS004G024082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P01LogArgument q11EdgeS004G024082P01LogK q11EdgeS004G024082P01LogDown q11EdgeS004G024082P01LogUp q11EdgeS004G024082P01LogY q11EdgeS004G024082P01LogH0 q11EdgeS004G024082P01LogP6 q11EdgeS004G024082P01LogPositive
    q11EdgeS004G024082P01LogDown_exact q11EdgeS004G024082P01LogUp_exact q11EdgeS004G024082P01LogY_exact q11EdgeS004G024082P01LogH0_exact q11EdgeS004G024082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P01LogDown = N3.frac (116148639865) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G024082P01LogUp = N3.frac (929189118921) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P01LogY = N3.frac (-21290313607) (253587593337) := rfl
  have hBridge7 : q11EdgeS004G024082P01LogH0 = N3.frac (15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604) (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995) := rfl
  have hBridge8 : q11EdgeS004G024082P01LogP6 = N3.frac (8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801) (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (116148639865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116148639864 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (253587593337 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253587593336 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21290313607 : Int) * 1 < (0 : Int) * 253587593337 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21290313606 rfl
  have hBridge16 : q11EdgeS004G024082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082P01LogY) = N3.frac (21290313607) (253587593337) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21290313607) (253587593337))
  have hInt18 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21290313607 : Int) * (15718117026850467821050467495410969004577180745649671463411559120918912672569736843151502596797653999992722970205604 : Int) * (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 : Int) = (-334643640813172899404826409151259363455204796510803606412550719793184884816456203968157660499096927581723047753549826428853628 : Int) * 253587593337 * 15681116666505690216541073497931975700644829443961911298262604578697643533570684810627417573752824481289961491440995 := rfl
  have hBridge22 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0) = N3.frac (-334643640813172899404826409151259363455204796510803606412550719793184884816456203968157660499096927581723047753549826428853628) (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-334643640813172899404826409151259363455204796510803606412550719793184884816456203968157660499096927581723047753549826428853628 : Int) * (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 : Int) = (-669287281626345798809652818302518726910409593021607212825101439586369769632912407936315320998193855163446095507099652857707256 : Int) * 1 * 3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) = N3.frac (-669287281626345798809652818302518726910409593021607212825101439586369769632912407936315320998193855163446095507099652857707256) (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17933457453881073299222509456329701557590102405401184349372883128510546111606413072879401697675173381832039002533903399855411277294943509090455590297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21290313607 : Int) * (8673306699503203527196517330647160009331830567722896469430673896428462570086060288756251107877441447903605851879266793184801 : Int) * (17933457453881073299222509456329701557590102405401184349372883128510546111606413072879401697675173381832039002533903399855411277294943509090455590297 : Int) = (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207 : Int) * 253587593337 * 70718985964146814664174177143213011451736590071131569498360845309821373012506216609993244819778899346887802679812942965070256801034690081 := rfl
  have hBridge32 : ((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) = N3.frac (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207) (17933457453881073299222509456329701557590102405401184349372883128510546111606413072879401697675173381832039002533903399855411277294943509090455590297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (253587593337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21290313607 : Int) * (-21290313607 : Int) * (64306667494451686795569 : Int) = (453277453484409350449 : Int) * 253587593337 * 253587593337 := rfl
  have hBridge37 : (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) = N3.frac (453277453484409350449) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082P01LogY ^ 2) = (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogY) := pow_two q11EdgeS004G024082P01LogY
  have hBridge39 : (q11EdgeS004G024082P01LogY ^ 2) = N3.frac (453277453484409350449) (64306667494451686795569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 64306667494451686795569 - (453277453484409350449 : Int) * 1) * (64306667494451686795569 : Int) = (63853390040967277445120 : Int) * 1 * 64306667494451686795569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2)) = N3.frac (63853390040967277445120) (64306667494451686795569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17933457453881073299222509456329701557590102405401184349372883128510546111606413072879401697675173381832039002533903399855411277294943509090455590297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (64306667494451686795569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17807050158283496895285582700882927413940720533273525344176633510837233582728430575364354084765479095432307203118998114143632381588116829190550978560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (63853390040967277445120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207 : Int) * 64306667494451686795569 * (17807050158283496895285582700882927413940720533273525344176633510837233582728430575364354084765479095432307203118998114143632381588116829190550978560 : Int) = (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207 : Int) * 17933457453881073299222509456329701557590102405401184349372883128510546111606413072879401697675173381832039002533903399855411277294943509090455590297 * (63853390040967277445120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))) = N3.frac (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207) (17807050158283496895285582700882927413940720533273525344176633510837233582728430575364354084765479095432307203118998114143632381588116829190550978560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17807050158283496895285582700882927413940720533273525344176633510837233582728430575364354084765479095432307203118998114143632381588116829190550978560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207 : Int) * (8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 : Int) = (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207 : Int) * 1 * 17807050158283496895285582700882927413940720533273525344176633510837233582728430575364354084765479095432307203118998114143632381588116829190550978560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2)))) = N3.frac (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207) (8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G024082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G024082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((929189118921 : Int) * 137438953472 - (116148639865 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G024082P01LogUp - q11EdgeS004G024082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (929189118920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (116148639865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (929189118920 : Int) = (1 : Int) * 1099511627776 * (116148639865 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082P01LogUp - q11EdgeS004G024082P01LogDown) / q11EdgeS004G024082P01LogDown) = N3.frac (1) (929189118920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-669287281626345798809652818302518726910409593021607212825101439586369769632912407936315320998193855163446095507099652857707256 : Int) * 8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 - (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207 : Int) * 3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315) * (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 : Int) = (-115387906976507798493766064211580636352937090594004068370653957789142862196464775657352567890035481970819783341248741282281100539952910671025210949883 : Int) * 3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 * 8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) = N3.frac (-115387906976507798493766064211580636352937090594004068370653957789142862196464775657352567890035481970819783341248741282281100539952910671025210949883) (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-115387906976507798493766064211580636352937090594004068370653957789142862196464775657352567890035481970819783341248741282281100539952910671025210949883 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560) * (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 : Int) = (79633321961772889925848738245575905269151078983094686354968035872118413360374368014258717782265516322322300264858710568343386297204271930172668410398630132004912629 : Int) * 685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) + ((q11EdgeS004G024082P01LogK : Rat) * L2.lo)) = N3.frac (79633321961772889925848738245575905269151078983094686354968035872118413360374368014258717782265516322322300264858710568343386297204271930172668410398630132004912629) (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (137114286218782926093698986796798541087343548106206145150160078033446698587008915430305526452694189034828765464016285478905969338228499584767242534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-669287281626345798809652818302518726910409593021607212825101439586369769632912407936315320998193855163446095507099652857707256 : Int) * 8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 + (184657419642117314195162407487688548862583719314209317708572136000310605357993440526729562068351916546647921292629980328125623595887207 : Int) * 3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315) * (137114286218782926093698986796798541087343548106206145150160078033446698587008915430305526452694189034828765464016285478905969338228499584767242534912 : Int) = (-23077581395295872250228235629038916268436797311495846095575913910843148417504145564825487380038873123652251429220111500480407104596475864998288864001 : Int) * 3976536636295898019428717216951001964464086657707136992421083084537212241471310527301988423515318459516496719871929046190650315 * 8903525079141748447642791350441463706970360266636762672088316755418616791364215287682177042382739547716153601559499057071816190794058414595275489280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) = N3.frac (-23077581395295872250228235629038916268436797311495846095575913910843148417504145564825487380038873123652251429220111500480407104596475864998288864001) (137114286218782926093698986796798541087343548106206145150160078033446698587008915430305526452694189034828765464016285478905969338228499584767242534912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (137114286218782926093698986796798541087343548106206145150160078033446698587008915430305526452694189034828765464016285478905969338228499584767242534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (929189118920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23077581395295872250228235629038916268436797311495846095575913910843148417504145564825487380038873123652251429220111500480407104596475864998288864001 : Int) * 929189118920 + (1 : Int) * 137114286218782926093698986796798541087343548106206145150160078033446698587008915430305526452694189034828765464016285478905969338228499584767242534912) * (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 : Int) = (-115387906975741544355598151470867008778422401537737254203068726845955758893692527013651415127074991225207241092110944316198495313111698452887089676037 : Int) * 137114286218782926093698986796798541087343548106206145150160078033446698587008915430305526452694189034828765464016285478905969338228499584767242534912 * 929189118920 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) + ((q11EdgeS004G024082P01LogUp - q11EdgeS004G024082P01LogDown) / q11EdgeS004G024082P01LogDown)) = N3.frac (-115387906975741544355598151470867008778422401537737254203068726845955758893692527013651415127074991225207241092110944316198495313111698452887089676037) (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-115387906975741544355598151470867008778422401537737254203068726845955758893692527013651415127074991225207241092110944316198495313111698452887089676037 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560) * (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 : Int) = (79633321961845965615120575060732980849314241111947034642403440308635095484919832475016509277477172883212078164950333765558551710248378897424177215409262169725370891 : Int) * 685571431093914630468494933983992705436717740531030725750800390167233492935044577151527632263470945174143827320081427394529846691142497923836212674560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) + ((q11EdgeS004G024082P01LogUp - q11EdgeS004G024082P01LogDown) / q11EdgeS004G024082P01LogDown)) + ((q11EdgeS004G024082P01LogK : Rat) * L2.hi)) = N3.frac (79633321961845965615120575060732980849314241111947034642403440308635095484919832475016509277477172883212078164950333765558551710248378897424177215409262169725370891) (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1339188962797 : Int) * 65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 ≤ (79633321961772889925848738245575905269151078983094686354968035872118413360374368014258717782265516322322300264858710568343386297204271930172668410398630132004912629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16424630656733648401877658227227105406831906939447370267385545092501429422821381096689723570764292004070530741014999110327790129576838514112189481283239140449583104 rfl
  have hInt115 : (79633321961772889925848738245575905269151078983094686354968035872118413360374368014258717782265516322322300264858710568343386297204271930172668410398630132004912629 : Int) * 1099511627776 < ((1339188962797 : Int)+1) * 65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48956555932880707683756090207220441116902923967518908357225392995651789126434426508245696681413036599115487947194670708028709226801955004320066518716760859550416895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) + ((q11EdgeS004G024082P01LogK : Rat) * L2.lo))) = N3.frac (1339188962797) 1099511627776 := root129_rdn_cert (1339188962797 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1339188962799 : Int)-1) * 65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 < (79633321961845965615120575060732980849314241111947034642403440308635095484919832475016509277477172883212078164950333765558551710248378897424177215409262169725370891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31391014129249769103043710061837526848939996310668552090123825142093804239322974866731718231976721249736233164893322701192725620167215984916550261880135248737468415 rfl
  have hInt119 : (79633321961845965615120575060732980849314241111947034642403440308635095484919832475016509277477172883212078164950333765558551710248378897424177215409262169725370891 : Int) * 1099511627776 ≤ (1339188962799 : Int) * 65381186589614356085633748434447546523734830906966278624610938088153218549255807604935420252177328603186018688209669818356499356378793518432256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33990172460364586982590038372610019674794834596297726534487112946059414309932832738203702020200607353449785523316347117163773736211577533515705738119864751262531584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) + ((q11EdgeS004G024082P01LogUp - q11EdgeS004G024082P01LogDown) / q11EdgeS004G024082P01LogDown)) + ((q11EdgeS004G024082P01LogK : Rat) * L2.hi))) = N3.frac (1339188962799) 1099511627776 := root129_rup_cert (1339188962799 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082P01LogPositive.lo = N3.frac (1339188962797) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082P01LogPositive.hi = N3.frac (1339188962799) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1339188962797 : Int) * 1099511627776 = (1339188962797 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) + ((q11EdgeS004G024082P01LogK : Rat) * L2.lo))) = q11EdgeS004G024082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1339188962799 : Int) * 1099511627776 = (1339188962799 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082P01LogY * q11EdgeS004G024082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P01LogY) * q11EdgeS004G024082P01LogP6) / ((1 : Rat) - (q11EdgeS004G024082P01LogY ^ 2))))) + ((q11EdgeS004G024082P01LogUp - q11EdgeS004G024082P01LogDown) / q11EdgeS004G024082P01LogDown)) + ((q11EdgeS004G024082P01LogK : Rat) * L2.hi))) = q11EdgeS004G024082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082P01LogValue : QI := ⟨((1339188962797 : Rat) / 1099511627776), ((1339188962799 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P01LogValue_exact : logI q11EdgeS004G024082P01LogArgument = q11EdgeS004G024082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P01LogArgument q11EdgeS004G024082P01LogK q11EdgeS004G024082P01LogPositive q11EdgeS004G024082P01LogValue q11EdgeS004G024082P01LogK_exact q11EdgeS004G024082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P01LogArgument = N3.frac (29297898686404227157455486191919858906128369) (8667067774248228135298329726056047506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8667067774248228135298329726056047506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8667067774248228135298329726056047506249999 rfl
  have hInt7 : (0 : Int) * 8667067774248228135298329726056047506250000 < (29297898686404227157455486191919858906128369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29297898686404227157455486191919858906128368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P01LogPositive.lo = N3.frac (1339188962797) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082P01LogPositive.hi = N3.frac (1339188962799) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082P01LogValue.lo = N3.frac (1339188962797) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082P01LogValue.hi = N3.frac (1339188962799) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1339188962797 : Int) * 1099511627776 = (1339188962797 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082P01LogPositive.lo = q11EdgeS004G024082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1339188962799 : Int) * 1099511627776 = (1339188962799 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082P01LogPositive.hi = q11EdgeS004G024082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P01AtanMagnitude : Rat := ((4845317285637796629287 : Rat) / 2412633226975000000000)
def q11EdgeS004G024082P01AtanReduced : Rat := ((2412633226975000000000 : Rat) / 4845317285637796629287)
def q11EdgeS004G024082P01AtanRatio : Rat := ((-20050831687796629287 : Rat) / 12103267798250593258574)
def q11EdgeS004G024082P01AtanDown : Rat := ((-1821501677 : Rat) / 1099511627776)
def q11EdgeS004G024082P01AtanUp : Rat := ((-455375419 : Rat) / 274877906944)
def q11EdgeS004G024082P01AtanIndex : Nat := 2
theorem q11EdgeS004G024082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P01AtanArgument = q11EdgeS004G024082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P01AtanArgument = N3.frac (4845317285637796629287) (2412633226975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt5 : (0 : Int) * 2412633226975000000000 ≤ (4845317285637796629287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845317285637796629287 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P01AtanMagnitude = N3.frac (4845317285637796629287) (2412633226975000000000) := rfl
  have hInt8 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845317285637796629287 : Int) * 2412633226975000000000 = (4845317285637796629287 : Int) * 2412633226975000000000 := rfl
  have hBridge11 : q11EdgeS004G024082P01AtanArgument = q11EdgeS004G024082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P01AtanMagnitude = q11EdgeS004G024082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P01AtanMagnitude = N3.frac (4845317285637796629287) (2412633226975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt5 : (1 : Int) * 2412633226975000000000 < (4845317285637796629287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2432684058662796629286 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2412633226975000000000 * (4845317285637796629287 : Int) = (2412633226975000000000 : Int) * 1 * (4845317285637796629287 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P01AtanMagnitude) = N3.frac (2412633226975000000000) (4845317285637796629287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P01AtanReduced = N3.frac (2412633226975000000000) (4845317285637796629287) := rfl
  have hInt14 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2412633226975000000000 : Int) * 4845317285637796629287 = (2412633226975000000000 : Int) * 4845317285637796629287 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P01AtanMagnitude) = q11EdgeS004G024082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P01AtanIndex_exact : atIdx q11EdgeS004G024082P01AtanReduced = q11EdgeS004G024082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P01AtanReduced = N3.frac (2412633226975000000000) (4845317285637796629287) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4845317285637796629287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4845317285637796629286 rfl
  have hInt12 : (1 : Int) * 4845317285637796629287 ≤ (2412633226975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14455748530162203370713 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4845317285637796629287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4845317285637796629286 rfl
  have hInt24 : (3 : Int) * 4845317285637796629287 ≤ (2412633226975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4765113958886610112139 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4845317285637796629287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4845317285637796629286 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2412633226975000000000 : Int) * 8 < (5 : Int) * 4845317285637796629287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4925520612388983146434 rfl
  have hBridge37 : q11EdgeS004G024082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G024082P01AtanIndex]
theorem q11EdgeS004G024082P01AtanRatio_exact : (q11EdgeS004G024082P01AtanReduced - (q11EdgeS004G024082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P01AtanReduced * ((q11EdgeS004G024082P01AtanIndex : Rat) / 4)) = q11EdgeS004G024082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P01AtanReduced = N3.frac (2412633226975000000000) (4845317285637796629287) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G024082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9690634571275593258574 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2412633226975000000000 : Int) * 2 - (1 : Int) * 4845317285637796629287) * (9690634571275593258574 : Int) = (-20050831687796629287 : Int) * 4845317285637796629287 * 2 := rfl
  have hBridge16 : (q11EdgeS004G024082P01AtanReduced - ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20050831687796629287) (9690634571275593258574) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2412633226975000000000 : Int) * (1 : Int) * (4845317285637796629287 : Int) = (1206316613487500000000 : Int) * 4845317285637796629287 * 2 := rfl
  have hBridge22 : (q11EdgeS004G024082P01AtanReduced * ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1206316613487500000000) (4845317285637796629287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4845317285637796629287 + (1206316613487500000000 : Int) * 1) * (4845317285637796629287 : Int) = (6051633899125296629287 : Int) * 1 * 4845317285637796629287 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P01AtanReduced * ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6051633899125296629287) (4845317285637796629287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9690634571275593258574 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4845317285637796629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12103267798250593258574 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6051633899125296629287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20050831687796629287 : Int) * 4845317285637796629287 * (12103267798250593258574 : Int) = (-20050831687796629287 : Int) * 9690634571275593258574 * (6051633899125296629287 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P01AtanReduced - ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P01AtanReduced * ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20050831687796629287) (12103267798250593258574) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P01AtanRatio = N3.frac (-20050831687796629287) (12103267798250593258574) := rfl
  have hInt35 : (12103267798250593258574 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12103267798250593258574 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20050831687796629287 : Int) * 12103267798250593258574 = (-20050831687796629287 : Int) * 12103267798250593258574 := rfl
  have hBridge38 : ((q11EdgeS004G024082P01AtanReduced - ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P01AtanReduced * ((q11EdgeS004G024082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P01AtanDown_exact : rdn q11EdgeS004G024082P01AtanRatio = q11EdgeS004G024082P01AtanDown := by
  have hBridge1 : q11EdgeS004G024082P01AtanRatio = N3.frac (-20050831687796629287) (12103267798250593258574) := rfl
  have hInt2 : 0 < (12103267798250593258574 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-1821501677 : Int) * 12103267798250593258574 ≤ (-20050831687796629287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4381679984542031352886 rfl
  have hInt4 : (-20050831687796629287 : Int) * 1099511627776 < ((-1821501677 : Int)+1) * 12103267798250593258574 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7721587813708561905687 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P01AtanRatio) = N3.frac (-1821501677) 1099511627776 := root129_rdn_cert (-1821501677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1821501677 : Int) * 1099511627776 = (-1821501677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P01AtanRatio) = q11EdgeS004G024082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P01AtanUp_exact : rup q11EdgeS004G024082P01AtanRatio = q11EdgeS004G024082P01AtanUp := by
  have hBridge1 : q11EdgeS004G024082P01AtanRatio = N3.frac (-20050831687796629287) (12103267798250593258574) := rfl
  have hInt2 : 0 < (12103267798250593258574 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-1821501676 : Int)-1) * 12103267798250593258574 < (-20050831687796629287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4381679984542031352885 rfl
  have hInt4 : (-20050831687796629287 : Int) * 1099511627776 ≤ (-1821501676 : Int) * 12103267798250593258574 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7721587813708561905688 rfl
  have hBridge5 : (rup q11EdgeS004G024082P01AtanRatio) = N3.frac (-1821501676) 1099511627776 := root129_rup_cert (-1821501676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P01AtanUp = N3.frac (-455375419) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1821501676 : Int) * 274877906944 = (-455375419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P01AtanRatio) = q11EdgeS004G024082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P01AtanH0 : Rat := ((8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G024082P01AtanH1 : Rat := ((2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G024082P01AtanH2 : Rat := ((1224422615606874374963261685756408507471360081747762479386647529906841792413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G024082P01AtanH3 : Rat := ((144688353245085033099541621917854448560199207441199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G024082P01AtanH4 : Rat := ((13298154154945687097456975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G024082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P01AtanP1 : Rat := ((3317868359313812329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G024082P01AtanP2 : Rat := ((11008250449735728875204874399832404241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G024082P01AtanP3 : Rat := ((36523925858580219458691778926613640921675194503537687289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G024082P01AtanP4 : Rat := ((121181577964106877043173944135697568669927471859259005588892749138434786081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G024082P01AtanP5 : Rat := ((402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G024082P01AtanP6 : Rat := ((1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G024082P01AtanH6_exact : hsum (-q11EdgeS004G024082P01AtanDown ^ 2) 6 0 = q11EdgeS004G024082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge8 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (-3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P01AtanH5_exact : hsum (-q11EdgeS004G024082P01AtanDown ^ 2) 5 1 = q11EdgeS004G024082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge8 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (-3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3317868359313812329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH6)) = q11EdgeS004G024082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P01AtanDown ^ 2) 5 0 q11EdgeS004G024082P01AtanH6 q11EdgeS004G024082P01AtanH5 q11EdgeS004G024082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff850e69860adc89 : q11EdgeS004G024082P01AtanH4 = N3.frac (13298154154945687097456975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanH4_exact : hsum (-q11EdgeS004G024082P01AtanDown ^ 2) 4 2 = q11EdgeS004G024082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge8 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (-3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P01AtanH4 = N3.frac (13298154154945687097456975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff850e69860adc89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3317868359313812329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3317868359313812329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH5) = N3.frac (-3317868359313812329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3317868359313812329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298154154945687097456975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH5)) = N3.frac (13298154154945687097456975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298154154945687097456975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298154154945687097456975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH5)) = q11EdgeS004G024082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P01AtanDown ^ 2) 4 1 q11EdgeS004G024082P01AtanH5 q11EdgeS004G024082P01AtanH4 q11EdgeS004G024082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_983e4c0c11b2326c : q11EdgeS004G024082P01AtanH3 = N3.frac (144688353245085033099541621917854448560199207441199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanH3_exact : hsum (-q11EdgeS004G024082P01AtanDown ^ 2) 3 3 = q11EdgeS004G024082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge8 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (-3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P01AtanH3 = N3.frac (144688353245085033099541621917854448560199207441199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_983e4c0c11b2326c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P01AtanH4 = N3.frac (13298154154945687097456975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff850e69860adc89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3317868359313812329 : Int) * (13298154154945687097456975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-44121524907971803310931579652912248302044775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH4) = N3.frac (-44121524907971803310931579652912248302044775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-44121524907971803310931579652912248302044775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688353245085033099541621917854448560199207441199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH4)) = N3.frac (144688353245085033099541621917854448560199207441199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688353245085033099541621917854448560199207441199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688353245085033099541621917854448560199207441199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH4)) = q11EdgeS004G024082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P01AtanDown ^ 2) 3 2 q11EdgeS004G024082P01AtanH4 q11EdgeS004G024082P01AtanH3 q11EdgeS004G024082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0f2d589f8e7f85e3 : q11EdgeS004G024082P01AtanH2 = N3.frac (1224422615606874374963261685756408507471360081747762479386647529906841792413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanH2_exact : hsum (-q11EdgeS004G024082P01AtanDown ^ 2) 2 4 = q11EdgeS004G024082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge8 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (-3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P01AtanH2 = N3.frac (1224422615606874374963261685756408507471360081747762479386647529906841792413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f2d589f8e7f85e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P01AtanH3 = N3.frac (144688353245085033099541621917854448560199207441199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_983e4c0c11b2326c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3317868359313812329 : Int) * (144688353245085033099541621917854448560199207441199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-480056909193087592696451686804799417251757408291718325113517788742471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH3) = N3.frac (-480056909193087592696451686804799417251757408291718325113517788742471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-480056909193087592696451686804799417251757408291718325113517788742471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224422615606874374963261685756408507471360081747762479386647529906841792413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH3)) = N3.frac (1224422615606874374963261685756408507471360081747762479386647529906841792413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224422615606874374963261685756408507471360081747762479386647529906841792413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224422615606874374963261685756408507471360081747762479386647529906841792413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH3)) = q11EdgeS004G024082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P01AtanDown ^ 2) 2 3 q11EdgeS004G024082P01AtanH3 q11EdgeS004G024082P01AtanH2 q11EdgeS004G024082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cefa55345a76daf0 : q11EdgeS004G024082P01AtanH1 = N3.frac (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanH1_exact : hsum (-q11EdgeS004G024082P01AtanDown ^ 2) 1 5 = q11EdgeS004G024082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge8 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (-3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P01AtanH1 = N3.frac (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cefa55345a76daf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P01AtanH2 = N3.frac (1224422615606874374963261685756408507471360081747762479386647529906841792413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f2d589f8e7f85e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3317868359313812329 : Int) * (1224422615606874374963261685756408507471360081747762479386647529906841792413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4062473054750306984262372730625829207461325394331555957455243300758554953528102136178658059877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH2) = N3.frac (-4062473054750306984262372730625829207461325394331555957455243300758554953528102136178658059877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4062473054750306984262372730625829207461325394331555957455243300758554953528102136178658059877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH2)) = N3.frac (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH2)) = q11EdgeS004G024082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P01AtanDown ^ 2) 1 4 q11EdgeS004G024082P01AtanH2 q11EdgeS004G024082P01AtanH1 q11EdgeS004G024082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_13f90d2a4ab8e1d8 : q11EdgeS004G024082P01AtanH0 = N3.frac (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanH0_exact : hsum (-q11EdgeS004G024082P01AtanDown ^ 2) 0 6 = q11EdgeS004G024082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge8 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (-3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P01AtanH0 = N3.frac (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13f90d2a4ab8e1d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P01AtanH1 = N3.frac (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cefa55345a76daf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3317868359313812329 : Int) * (2467060964015596394859265808253102066536916261996539617732875601791363024721686307174385031753685403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8185383513005579007920747780168318240678320552085535621820971560648170491672041982569843749000566256211226647648733587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH1) = N3.frac (-8185383513005579007920747780168318240678320552085535621820971560648170491672041982569843749000566256211226647648733587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8185383513005579007920747780168318240678320552085535621820971560648170491672041982569843749000566256211226647648733587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH1)) = N3.frac (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P01AtanDown ^ 2)) * q11EdgeS004G024082P01AtanH1)) = q11EdgeS004G024082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P01AtanDown ^ 2) 0 5 q11EdgeS004G024082P01AtanH1 q11EdgeS004G024082P01AtanH0 q11EdgeS004G024082P01AtanH1_exact hBridge33
theorem q11EdgeS004G024082P01AtanP0_exact : (q11EdgeS004G024082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f310f5ead1d1dce : q11EdgeS004G024082P01AtanP1 = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanP1_exact : (q11EdgeS004G024082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P01AtanP1 = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f310f5ead1d1dce
  have hBridge2 : q11EdgeS004G024082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge10 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3317868359313812329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01AtanP0 * (q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3317868359313812329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3317868359313812329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P01AtanP0 * (q11EdgeS004G024082P01AtanDown ^ 2)) = q11EdgeS004G024082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01AtanDown ^ 2) 0 q11EdgeS004G024082P01AtanP0 q11EdgeS004G024082P01AtanP1 q11EdgeS004G024082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1dedb7dee7400b7d : q11EdgeS004G024082P01AtanP2 = N3.frac (11008250449735728875204874399832404241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanP2_exact : (q11EdgeS004G024082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P01AtanP2 = N3.frac (11008250449735728875204874399832404241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dedb7dee7400b7d
  have hBridge2 : q11EdgeS004G024082P01AtanP1 = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f310f5ead1d1dce
  have hBridge3 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge10 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3317868359313812329 : Int) * (3317868359313812329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11008250449735728875204874399832404241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01AtanP1 * (q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (11008250449735728875204874399832404241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11008250449735728875204874399832404241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11008250449735728875204874399832404241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P01AtanP1 * (q11EdgeS004G024082P01AtanDown ^ 2)) = q11EdgeS004G024082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01AtanDown ^ 2) 1 q11EdgeS004G024082P01AtanP1 q11EdgeS004G024082P01AtanP2 q11EdgeS004G024082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a386bdfa4764ab6 : q11EdgeS004G024082P01AtanP3 = N3.frac (36523925858580219458691778926613640921675194503537687289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanP3_exact : (q11EdgeS004G024082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P01AtanP3 = N3.frac (36523925858580219458691778926613640921675194503537687289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a386bdfa4764ab6
  have hBridge2 : q11EdgeS004G024082P01AtanP2 = N3.frac (11008250449735728875204874399832404241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dedb7dee7400b7d
  have hBridge3 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge10 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11008250449735728875204874399832404241 : Int) * (3317868359313812329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36523925858580219458691778926613640921675194503537687289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01AtanP2 * (q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (36523925858580219458691778926613640921675194503537687289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36523925858580219458691778926613640921675194503537687289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36523925858580219458691778926613640921675194503537687289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P01AtanP2 * (q11EdgeS004G024082P01AtanDown ^ 2)) = q11EdgeS004G024082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01AtanDown ^ 2) 2 q11EdgeS004G024082P01AtanP2 q11EdgeS004G024082P01AtanP3 q11EdgeS004G024082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ac1874cd178dc35 : q11EdgeS004G024082P01AtanP4 = N3.frac (121181577964106877043173944135697568669927471859259005588892749138434786081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanP4_exact : (q11EdgeS004G024082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P01AtanP4 = N3.frac (121181577964106877043173944135697568669927471859259005588892749138434786081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ac1874cd178dc35
  have hBridge2 : q11EdgeS004G024082P01AtanP3 = N3.frac (36523925858580219458691778926613640921675194503537687289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a386bdfa4764ab6
  have hBridge3 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge10 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36523925858580219458691778926613640921675194503537687289 : Int) * (3317868359313812329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (121181577964106877043173944135697568669927471859259005588892749138434786081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01AtanP3 * (q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (121181577964106877043173944135697568669927471859259005588892749138434786081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121181577964106877043173944135697568669927471859259005588892749138434786081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (121181577964106877043173944135697568669927471859259005588892749138434786081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P01AtanP3 * (q11EdgeS004G024082P01AtanDown ^ 2)) = q11EdgeS004G024082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01AtanDown ^ 2) 3 q11EdgeS004G024082P01AtanP3 q11EdgeS004G024082P01AtanP4 q11EdgeS004G024082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5dce97d2d5c73b8d : q11EdgeS004G024082P01AtanP5 = N3.frac (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanP5_exact : (q11EdgeS004G024082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P01AtanP5 = N3.frac (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dce97d2d5c73b8d
  have hBridge2 : q11EdgeS004G024082P01AtanP4 = N3.frac (121181577964106877043173944135697568669927471859259005588892749138434786081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ac1874cd178dc35
  have hBridge3 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge10 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121181577964106877043173944135697568669927471859259005588892749138434786081 : Int) * (3317868359313812329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01AtanP4 * (q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P01AtanP4 * (q11EdgeS004G024082P01AtanDown ^ 2)) = q11EdgeS004G024082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01AtanDown ^ 2) 4 q11EdgeS004G024082P01AtanP4 q11EdgeS004G024082P01AtanP5 q11EdgeS004G024082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_543a28d8e0d089fd : q11EdgeS004G024082P01AtanP6 = N3.frac (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanP6_exact : (q11EdgeS004G024082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P01AtanP6 = N3.frac (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_543a28d8e0d089fd
  have hBridge2 : q11EdgeS004G024082P01AtanP5 = N3.frac (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dce97d2d5c73b8d
  have hBridge3 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1821501677 : Int) * (-1821501677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3317868359313812329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P01AtanDown ^ 2) = (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanDown) := pow_two q11EdgeS004G024082P01AtanDown
  have hBridge10 : (q11EdgeS004G024082P01AtanDown ^ 2) = N3.frac (3317868359313812329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402064523258830118248661763670899614444521219770645728034427442969011737661428474713695392649 : Int) * (3317868359313812329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P01AtanP5 * (q11EdgeS004G024082P01AtanDown ^ 2)) = N3.frac (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P01AtanP5 * (q11EdgeS004G024082P01AtanDown ^ 2)) = q11EdgeS004G024082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P01AtanDown ^ 2) 5 q11EdgeS004G024082P01AtanP5 q11EdgeS004G024082P01AtanP6 q11EdgeS004G024082P01AtanP5_exact hBridge19
def q11EdgeS004G024082P01AtanSeries : QI := ⟨((-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333 : Rat) / (45045 * 2 ^ 520)), ((-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G024082P01AtanShifted : QI := ⟨((6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G024082P01AtanPositive : QI := ⟨((3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G024082P01AtanValue : QI := ⟨((1219144388901 : Rat) / 1099511627776), ((1219144388903 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e6fb00e09526f512 : q11EdgeS004G024082P01AtanSeries.lo = N3.frac (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14669f610cc2853b : q11EdgeS004G024082P01AtanSeries.hi = N3.frac (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanSeries_exact : atser q11EdgeS004G024082P01AtanRatio = q11EdgeS004G024082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P01AtanRatio q11EdgeS004G024082P01AtanDown q11EdgeS004G024082P01AtanUp q11EdgeS004G024082P01AtanH0 q11EdgeS004G024082P01AtanP6 q11EdgeS004G024082P01AtanSeries
    q11EdgeS004G024082P01AtanDown_exact q11EdgeS004G024082P01AtanUp_exact q11EdgeS004G024082P01AtanH0_exact q11EdgeS004G024082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P01AtanDown = N3.frac (-1821501677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P01AtanUp = N3.frac (-455375419) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G024082P01AtanH0 = N3.frac (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13f90d2a4ab8e1d8
  have hBridge7 : q11EdgeS004G024082P01AtanP6 = N3.frac (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_543a28d8e0d089fd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1821501677 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1821501676 rfl
  have hBridge11 : q11EdgeS004G024082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1821501677 : Int) * (8947487642187625257578752010242655976234189893832707386422612849441783362117863067349738579271928585359148279658922415814253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-16297863745181535355327253746224119037644649036352728461819076335979956907968385848833912767655415357255926238690392168418553160002281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanH0) = N3.frac (-16297863745181535355327253746224119037644649036352728461819076335979956907968385848833912767655415357255926238690392168418553160002281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082P01AtanDown) = N3.frac (1821501677) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1821501677) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1821501677 : Int) * (1333997160123064821145591508999771469021588913515147943310093257456545329946082439218071410351020652354752169521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2429878064277400098096399994800044323439577755172449943642435799483490073123307482615967642660139276925815075701889786717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082P01AtanDown) * q11EdgeS004G024082P01AtanP6) = N3.frac (2429878064277400098096399994800044323439577755172449943642435799483490073123307482615967642660139276925815075701889786717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2429878064277400098096399994800044323439577755172449943642435799483490073123307482615967642660139276925815075701889786717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2429878064277400098096399994800044323439577755172449943642435799483490073123307482615967642660139276925815075701889786717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082P01AtanDown) * q11EdgeS004G024082P01AtanP6) / (13 : Rat)) = N3.frac (2429878064277400098096399994800044323439577755172449943642435799483490073123307482615967642660139276925815075701889786717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-16297863745181535355327253746224119037644649036352728461819076335979956907968385848833912767655415357255926238690392168418553160002281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2429878064277400098096399994800044323439577755172449943642435799483490073123307482615967642660139276925815075701889786717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanH0) - (((-q11EdgeS004G024082P01AtanDown) * q11EdgeS004G024082P01AtanP6) / (13 : Rat))) = N3.frac (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-16297863745181535355327253746224119037644649036352728461819076335979956907968385848833912767655415357255926238690392168418553160002281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2429878064277400098096399994800044323439577755172449943642435799483490073123307482615967642660139276925815075701889786717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-256137807719444787191784170413253268977845436831156336835028675064106030126056249468768477521627164822789381020496827449165653382057425983483185763979531262523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanH0) + (((-q11EdgeS004G024082P01AtanDown) * q11EdgeS004G024082P01AtanP6) / (13 : Rat))) = N3.frac (-256137807719444787191784170413253268977845436831156336835028675064106030126056249468768477521627164822789381020496827449165653382057425983483185763979531262523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-455375419 : Int) * 1099511627776 - (-1821501677 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G024082P01AtanUp - q11EdgeS004G024082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-256137807719444787191784170413253268977845436831156336835028675064106030126056249468768477521627164822789381020496827449165653382057425983483185763979531262523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanH0) + (((-q11EdgeS004G024082P01AtanDown) * q11EdgeS004G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P01AtanUp - q11EdgeS004G024082P01AtanDown)) = N3.frac (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082P01AtanSeries.lo = N3.frac (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6fb00e09526f512
  have hBridge53 : q11EdgeS004G024082P01AtanSeries.hi = N3.frac (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14669f610cc2853b
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanH0) - (((-q11EdgeS004G024082P01AtanDown) * q11EdgeS004G024082P01AtanP6) / (13 : Rat))) = q11EdgeS004G024082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082P01AtanDown * q11EdgeS004G024082P01AtanH0) + (((-q11EdgeS004G024082P01AtanDown) * q11EdgeS004G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P01AtanUp - q11EdgeS004G024082P01AtanDown)) = q11EdgeS004G024082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6710c5da3790afaf : q11EdgeS004G024082P01AtanShifted.lo = N3.frac (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdda7afe4f929d96 : q11EdgeS004G024082P01AtanShifted.hi = N3.frac (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanShifted_exact : atanS q11EdgeS004G024082P01AtanReduced = q11EdgeS004G024082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P01AtanReduced q11EdgeS004G024082P01AtanRatio q11EdgeS004G024082P01AtanIndex q11EdgeS004G024082P01AtanSeries q11EdgeS004G024082P01AtanShifted
    q11EdgeS004G024082P01AtanIndex_exact q11EdgeS004G024082P01AtanRatio_exact q11EdgeS004G024082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P01AtanSeries.lo = N3.frac (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6fb00e09526f512
  have hBridge9 : q11EdgeS004G024082P01AtanSeries.hi = N3.frac (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14669f610cc2853b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-256137807719444787191784170413253285816900422273539016643080639028413191562330092813846586963707255243375587765017681977821417016822615079381660378075753211333 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G024082P01AtanSeries.lo) = N3.frac (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-256137807578825623742800300350669221761812260588710733498685049573655304879731379493632135163307976410294385179602423336801892053731971919009644952357690284603 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G024082P01AtanSeries.hi) = N3.frac (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P01AtanShifted.lo = N3.frac (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6710c5da3790afaf
  have hBridge21 : q11EdgeS004G024082P01AtanShifted.hi = N3.frac (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdda7afe4f929d96
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G024082P01AtanSeries.lo) = q11EdgeS004G024082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G024082P01AtanSeries.hi) = q11EdgeS004G024082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_694b3d5cbbc2919a : q11EdgeS004G024082P01AtanPositive.lo = N3.frac (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d0aa3daf9497618 : q11EdgeS004G024082P01AtanPositive.hi = N3.frac (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P01AtanPositive_exact : atanP q11EdgeS004G024082P01AtanMagnitude = q11EdgeS004G024082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P01AtanMagnitude q11EdgeS004G024082P01AtanReduced q11EdgeS004G024082P01AtanShifted q11EdgeS004G024082P01AtanPositive
    q11EdgeS004G024082P01AtanReduced_exact q11EdgeS004G024082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P01AtanMagnitude = N3.frac (4845317285637796629287) (2412633226975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt7 : (1 : Int) * 2412633226975000000000 < (4845317285637796629287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2432684058662796629286 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P01AtanShifted.lo = N3.frac (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6710c5da3790afaf
  have hBridge24 : q11EdgeS004G024082P01AtanShifted.hi = N3.frac (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdda7afe4f929d96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1362410244593905713188853574824833143266225697992763087470976585935624859647197308552812726718549857280036915176495611896655834150885909404113908481843841583807221592875095281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P01AtanShifted.hi) = N3.frac (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6812051222956118077471940043298085802108337960480769958354758337278313938017396233947180465548804642686518465644191767516316768302303495042886179887051841792308174218782725963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P01AtanShifted.lo) = N3.frac (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P01AtanPositive.lo = N3.frac (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_694b3d5cbbc2919a
  have hBridge46 : q11EdgeS004G024082P01AtanPositive.hi = N3.frac (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0aa3daf9497618
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P01AtanShifted.hi) = q11EdgeS004G024082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P01AtanShifted.lo) = q11EdgeS004G024082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P01AtanValue_exact : atanI q11EdgeS004G024082P01AtanArgument = q11EdgeS004G024082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P01AtanArgument q11EdgeS004G024082P01AtanMagnitude q11EdgeS004G024082P01AtanPositive q11EdgeS004G024082P01AtanValue
    q11EdgeS004G024082P01AtanMagnitude_exact q11EdgeS004G024082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P01AtanArgument = N3.frac (4845317285637796629287) (2412633226975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt7 : (0 : Int) * 2412633226975000000000 ≤ (4845317285637796629287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845317285637796629287 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P01AtanPositive.lo = N3.frac (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_694b3d5cbbc2919a
  have hBridge10 : q11EdgeS004G024082P01AtanPositive.hi = N3.frac (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0aa3daf9497618
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1219144388901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1587558239543174835104836854589927999321455742140008933275459539161207938516566879367531492930319542785897303826004363300184946401708035406999605885405704634081172486331826176 rfl
  have hInt13 : (3269864351098193672805740150748246548119660864793622224106579879398898571189743021968908462821427613017298450023075006985390008941060509677306845913879147244889762353554107151 : Int) * 1099511627776 < ((1219144388901 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1361439359110459375590045743282056076910517077140188135570037654356598998664404427126806533246087512391336509904514504672018880020480115194744064619863133765918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P01AtanPositive.lo) = N3.frac (1219144388901) 1099511627776 := root129_rdn_cert (1219144388901 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1219144388903 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7937791294989588675619360949228871435913690156677877496037752981077564537307804199718156890827428044927643031906726378763414410146583914075529582202434491005000089241839992831 rfl
  have hInt17 : (16349321755504378852574753524533653510088466918397956201438823309876308142888442848499370655580606991462516811008071503273343292500691572063522687752117806116220337275995007157 : Int) * 1099511627776 ≤ (1219144388903 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6807196698278582377855052040131048945246173939723107848189732986511470148597052332753533240054607230958526036745867961097604721964356838933188770323909700994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G024082P01AtanPositive.hi) = N3.frac (1219144388903) 1099511627776 := root129_rup_cert (1219144388903 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P01AtanValue.lo = N3.frac (1219144388901) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G024082P01AtanValue.hi = N3.frac (1219144388903) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1219144388901 : Int) * 1099511627776 = (1219144388901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P01AtanPositive.lo) = q11EdgeS004G024082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1219144388903 : Int) * 1099511627776 = (1219144388903 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P01AtanPositive.hi) = q11EdgeS004G024082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P01 : EV := ⟨⟨((36441349289 : Rat) / 137438953472), ((72882698579 : Rat) / 274877906944)⟩, ⟨((1339188962797 : Rat) / 2199023255552), ((1339188962799 : Rat) / 2199023255552)⟩, ⟨((1219144388901 : Rat) / 1099511627776), ((1219144388903 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G024082P01AtU_exact : edge q11EdgeS004G024082P01U q11EdgeS004G024082Y = q11EdgeS004G024082P01 := by
  refine q11Edge082_exact q11EdgeS004G024082P01U q11EdgeS004G024082Y q11EdgeS004G024082P01LogArgument q11EdgeS004G024082P01AtanArgument q11EdgeS004G024082P01LogValue q11EdgeS004G024082P01AtanValue q11EdgeS004G024082P01
    q11EdgeS004G024082P01LogArgument_exact q11EdgeS004G024082P01AtanArgument_exact q11EdgeS004G024082P01LogValue_exact q11EdgeS004G024082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P01U = N3.frac (4845317285637796629287) (2943988412723159502500) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (2943988412723159502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2943988412723159502499 rfl
  have hInt18 : (0 : Int) * 2943988412723159502500 ≤ (4845317285637796629287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845317285637796629287 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P01LogValue.lo = N3.frac (1339188962797) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082P01LogValue.hi = N3.frac (1339188962799) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1339188962797 : Int) * (2199023255552 : Int) = (1339188962797 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.lo) = N3.frac (1339188962797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1339188962799 : Int) * (2199023255552 : Int) = (1339188962799 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.hi) = N3.frac (1339188962799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P01AtanValue.lo = N3.frac (1219144388901) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G024082P01AtanValue.hi = N3.frac (1219144388903) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1339188962797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-859834292755 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.lo) - (1 : Rat)) = N3.frac (-859834292755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4845317285637796629287 : Int) * (-859834292755 : Int) * (1294779796730769445378982936576000 : Int) = (-833233992293990236767902112983137 : Int) * 2943988412723159502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.lo) - (1 : Rat))) = N3.frac (-833233992293990236767902112983137) (1294779796730769445378982936576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (1219144388901 : Int) * (10115467161959136292023304192 : Int) = (9191713316070887511888984375 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.lo) = N3.frac (9191713316070887511888984375) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-833233992293990236767902112983137 : Int) * 10115467161959136292023304192 + (9191713316070887511888984375 : Int) * 1294779796730769445378982936576000) * (1294779796730769445378982936576000 : Int) = (343305312163083364753887887016863 : Int) * 1294779796730769445378982936576000 * 10115467161959136292023304192 := rfl
  have hBridge57 : ((q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.lo)) = N3.frac (343305312163083364753887887016863) (1294779796730769445378982936576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1339188962799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-859834292753 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.hi) - (1 : Rat)) = N3.frac (-859834292753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4845317285637796629287 : Int) * (-859834292753 : Int) * (6473898983653847226894914682880000 : Int) = (-4166169961460260549268234971657111 : Int) * 2943988412723159502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.hi) - (1 : Rat))) = N3.frac (-4166169961460260549268234971657111) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (1219144388903 : Int) * (10115467161959136292023304192 : Int) = (9191713316085966469557578125 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.hi) = N3.frac (9191713316085966469557578125) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4166169961460260549268234971657111 : Int) * 10115467161959136292023304192 + (9191713316085966469557578125 : Int) * 6473898983653847226894914682880000) * (6473898983653847226894914682880000 : Int) = (1716526560834757991248615028342889 : Int) * 6473898983653847226894914682880000 * 10115467161959136292023304192 := rfl
  have hBridge77 : ((q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.hi)) = N3.frac (1716526560834757991248615028342889) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1294779796730769445378982936576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (291530794312 : Int) * 1294779796730769445378982936576000 ≤ (343305312163083364753887887016863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 528484733459822907824616335474688 rfl
  have hInt80 : (343305312163083364753887887016863 : Int) * 1099511627776 < ((291530794312 : Int)+1) * 1294779796730769445378982936576000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766295063270946537554366601101311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.lo))) = N3.frac (291530794312) 1099511627776 := root129_rdn_cert (291530794312 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6473898983653847226894914682880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((291530794316 : Int)-1) * 6473898983653847226894914682880000 < (1716526560834757991248615028342889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4486565254454163984703528437284863 rfl
  have hInt84 : (1716526560834757991248615028342889 : Int) * 1099511627776 ≤ (291530794316 : Int) * 6473898983653847226894914682880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1987333729199683242191386245595136 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.hi))) = N3.frac (291530794316) 1099511627776 := root129_rup_cert (291530794316 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P01.g.lo = N3.frac (36441349289) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (291530794312 : Int) * 137438953472 = (36441349289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.lo))) = q11EdgeS004G024082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P01.g.hi = N3.frac (72882698579) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (291530794316 : Int) * 274877906944 = (72882698579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P01AtanValue.hi))) = q11EdgeS004G024082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P01.l.lo = N3.frac (1339188962797) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1339188962797 : Int) * 2199023255552 = (1339188962797 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.lo) = q11EdgeS004G024082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P01.l.hi = N3.frac (1339188962799) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1339188962799 : Int) * 2199023255552 = (1339188962799 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P01LogValue.hi) = q11EdgeS004G024082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P01.a.lo = N3.frac (1219144388901) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1219144388901 : Int) * 1099511627776 = (1219144388901 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G024082P01AtanValue.lo = q11EdgeS004G024082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P01.a.hi = N3.frac (1219144388903) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1219144388903 : Int) * 1099511627776 = (1219144388903 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G024082P01AtanValue.hi = q11EdgeS004G024082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P01_exact : edge (q11EdgeS004G024082X - pinnedEdge 1) q11EdgeS004G024082Y = q11EdgeS004G024082P01 := by
  rw [q11EdgeS004G024082P01U_exact]
  exact q11EdgeS004G024082P01AtU_exact

end Li2Lean.P0.Q11Data
end
