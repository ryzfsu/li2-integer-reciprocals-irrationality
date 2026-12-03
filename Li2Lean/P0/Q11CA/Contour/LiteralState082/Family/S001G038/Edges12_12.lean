/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G038.Coordinates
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
def q11EdgeS001G038082F03U : Rat := ((7398215930623865065941 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082F03LogArgument : Rat := ((54763374562809009881400245900761568278215481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082F03AtanArgument : Rat := ((7398215930623865065941 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082F03U_exact : q11EdgeS001G038082X + frequencyEdge 3 = q11EdgeS001G038082F03U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 2 + (7 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (7398215930623865065941 : Int) * 1254542340027424045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G038082X + frequencyEdge 3) = N3.frac (7398215930623865065941) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082F03U = N3.frac (7398215930623865065941) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7398215930623865065941 : Int) * 1254542340027424045000 = (7398215930623865065941 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X + frequencyEdge 3) = q11EdgeS001G038082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082F03LogArgument_exact : q11EdgeS001G038082F03U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082F03LogArgument := by
  have hBridge1 : q11EdgeS001G038082F03U = N3.frac (7398215930623865065941) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7398215930623865065941 : Int) * (7398215930623865065941 : Int) * (1573876482921484851173882678244162025000000 : Int) = (54733598956136741838419620900761568278215481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082F03U * q11EdgeS001G038082F03U) = N3.frac (54733598956136741838419620900761568278215481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03U ^ 2) = (q11EdgeS001G038082F03U * q11EdgeS001G038082F03U) := pow_two q11EdgeS001G038082F03U
  have hBridge8 : (q11EdgeS001G038082F03U ^ 2) = N3.frac (54733598956136741838419620900761568278215481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54733598956136741838419620900761568278215481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (54763374562809009881400245900761568278215481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082F03U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (54763374562809009881400245900761568278215481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082F03LogArgument = N3.frac (54763374562809009881400245900761568278215481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54763374562809009881400245900761568278215481 : Int) * 1573876482921484851173882678244162025000000 = (54763374562809009881400245900761568278215481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082F03U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082F03AtanArgument_exact : q11EdgeS001G038082F03U / q11EdgeS001G038082Y = q11EdgeS001G038082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G038082F03U = N3.frac (7398215930623865065941) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7398215930623865065941 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (7398215930623865065941 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082F03U / q11EdgeS001G038082Y) = N3.frac (7398215930623865065941) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082F03AtanArgument = N3.frac (7398215930623865065941) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7398215930623865065941 : Int) * 172556097175000000000 = (7398215930623865065941 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082F03U / q11EdgeS001G038082Y) = q11EdgeS001G038082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082F03LogK : Int := 5
def q11EdgeS001G038082F03LogDown : Rat := ((1195554570225 : Rat) / 1099511627776)
def q11EdgeS001G038082F03LogUp : Rat := ((597777285113 : Rat) / 549755813888)
def q11EdgeS001G038082F03LogY : Rat := ((96042942449 : Rat) / 2295066198001)
theorem q11EdgeS001G038082F03LogK_exact : logRed q11EdgeS001G038082F03LogArgument = q11EdgeS001G038082F03LogK := by
  have hBridge1 : q11EdgeS001G038082F03LogArgument = N3.frac (54763374562809009881400245900761568278215481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-58696926579104543574403770236066058817079 : Int) * 54763374562809009881400245900761568278215481 + (2042372327700355506995132707036796109273837 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082F03LogArgument.num = (54763374562809009881400245900761568278215481 : Int) ∧ q11EdgeS001G038082F03LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-58696926579104543574403770236066058817079) (2042372327700355506995132707036796109273837) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54763374562809009881400245900761568278215481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54763374562809009881400245900761568278215481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54763374562809009881400245900761568278215481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50364047453487515237564245703813184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54763374562809009881400245900761568278215481 : Int) * 1 * (50364047453487515237564245703813184800000000 : Int) = (54763374562809009881400245900761568278215481 : Int) * 1573876482921484851173882678244162025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082F03LogArgument / pow2z (5 : Int)) = N3.frac (54763374562809009881400245900761568278215481) (50364047453487515237564245703813184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50364047453487515237564245703813184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50364047453487515237564245703813184799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54763374562809009881400245900761568278215481 : Int) * 3 ≤ (4 : Int) * 50364047453487515237564245703813184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37166066125523031306056245112968034365353557 rfl
  have hBridge42 : (q11EdgeS001G038082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50364047453487515237564245703813184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50364047453487515237564245703813184799999999 rfl
  have hInt45 : (2 : Int) * 50364047453487515237564245703813184800000000 ≤ (54763374562809009881400245900761568278215481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63562028781451999169072246294658335234646443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G038082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54763374562809009881400245900761568278215481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G038082F03LogDown_exact : rdn (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK) = q11EdgeS001G038082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogArgument = N3.frac (54763374562809009881400245900761568278215481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50364047453487515237564245703813184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54763374562809009881400245900761568278215481 : Int) * 1 * (50364047453487515237564245703813184800000000 : Int) = (54763374562809009881400245900761568278215481 : Int) * 1573876482921484851173882678244162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK) = N3.frac (54763374562809009881400245900761568278215481) (50364047453487515237564245703813184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50364047453487515237564245703813184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195554570225 : Int) * 50364047453487515237564245703813184800000000 ≤ (54763374562809009881400245900761568278215481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15154848447992528264348498390766574792800256 rfl
  have hInt18 : (54763374562809009881400245900761568278215481 : Int) * 1099511627776 < ((1195554570225 : Int)+1) * 50364047453487515237564245703813184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35209199005494986973215747313046610007199743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK)) = N3.frac (1195554570225) 1099511627776 := root129_rdn_cert (1195554570225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F03LogDown = N3.frac (1195554570225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195554570225 : Int) * 1099511627776 = (1195554570225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK)) = q11EdgeS001G038082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F03LogUp_exact : rup (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK) = q11EdgeS001G038082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogArgument = N3.frac (54763374562809009881400245900761568278215481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50364047453487515237564245703813184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54763374562809009881400245900761568278215481 : Int) * 1 * (50364047453487515237564245703813184800000000 : Int) = (54763374562809009881400245900761568278215481 : Int) * 1573876482921484851173882678244162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK) = N3.frac (54763374562809009881400245900761568278215481) (50364047453487515237564245703813184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50364047453487515237564245703813184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195554570226 : Int)-1) * 50364047453487515237564245703813184800000000 < (54763374562809009881400245900761568278215481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15154848447992528264348498390766574792800255 rfl
  have hInt18 : (54763374562809009881400245900761568278215481 : Int) * 1099511627776 ≤ (1195554570226 : Int) * 50364047453487515237564245703813184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35209199005494986973215747313046610007199744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK)) = N3.frac (1195554570226) 1099511627776 := root129_rup_cert (1195554570226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082F03LogUp = N3.frac (597777285113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195554570226 : Int) * 549755813888 = (597777285113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082F03LogArgument / pow2z q11EdgeS001G038082F03LogK)) = q11EdgeS001G038082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082F03LogY_exact : logCoordinate q11EdgeS001G038082F03LogDown = q11EdgeS001G038082F03LogY := by
  have hBridge1 : q11EdgeS001G038082F03LogDown = N3.frac (1195554570225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1195554570225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (96042942449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082F03LogDown - (1 : Rat)) = N3.frac (96042942449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1195554570225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2295066198001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082F03LogDown + (1 : Rat)) = N3.frac (2295066198001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96042942449 : Int) * 1099511627776 * (2295066198001 : Int) = (96042942449 : Int) * 1099511627776 * (2295066198001 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082F03LogDown - (1 : Rat)) / (q11EdgeS001G038082F03LogDown + (1 : Rat))) = N3.frac (96042942449) (2295066198001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082F03LogDown = ((q11EdgeS001G038082F03LogDown - (1 : Rat)) / (q11EdgeS001G038082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082F03LogDown = N3.frac (96042942449) (2295066198001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt23 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96042942449 : Int) * 2295066198001 = (96042942449 : Int) * 2295066198001 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082F03LogDown = q11EdgeS001G038082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082F03LogH0 : Rat := ((14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108 : Rat) / 14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465)
def q11EdgeS001G038082F03LogH1 : Rat := ((890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843 : Rat) / 2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465)
def q11EdgeS001G038082F03LogH2 : Rat := ((101402387739799369124930314274228185697186972359942786222622524465008132481888 : Rat) / 506377661700030429108175860783982780059459018226695020211881841736254156423465)
def q11EdgeS001G038082F03LogH3 : Rat := ((2750477141877763039793413203250229112377545228853039 : Rat) / 19227114000742376873834312311852079616869045732856693)
def q11EdgeS001G038082F03LogH4 : Rat := ((58023635606422776035414420 : Rat) / 521465556467469768303204099)
def q11EdgeS001G038082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F03LogP1 : Rat := ((9224246794261926117601 : Rat) / 5267328853206765336396001)
def q11EdgeS001G038082F03LogP2 : Rat := ((85086728921451420737160387733469532881995201 : Rat) / 27744753247824497653440566106568657455799488792001)
def q11EdgeS001G038082F03LogP3 : Rat := ((784860986487931782127261315933863267011697311861035605472643632801 : Rat) / 146140739307368089208708762131019561344721217381441564274713374238457188001)
def q11EdgeS001G038082F03LogP4 : Rat := ((7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401 : Rat) / 769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001)
def q11EdgeS001G038082F03LogP5 : Rat := ((66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001 : Rat) / 4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001)
def q11EdgeS001G038082F03LogP6 : Rat := ((616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601 : Rat) / 21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001)
theorem q11EdgeS001G038082F03LogH6_exact : hsum (q11EdgeS001G038082F03LogY ^ 2) 6 0 = q11EdgeS001G038082F03LogH6 := by
  have hBridge1 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt2 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge6 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge8 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082F03LogH5_exact : hsum (q11EdgeS001G038082F03LogY ^ 2) 5 1 = q11EdgeS001G038082F03LogH5 := by
  have hBridge1 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt2 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge6 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge8 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9224246794261926117601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5267328853206765336396001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH6)) = q11EdgeS001G038082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 5 0 q11EdgeS001G038082F03LogH6 q11EdgeS001G038082F03LogH5 q11EdgeS001G038082F03LogH6_exact hBridge32
theorem q11EdgeS001G038082F03LogH4_exact : hsum (q11EdgeS001G038082F03LogY ^ 2) 4 2 = q11EdgeS001G038082F03LogH4 := by
  have hBridge1 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt2 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge6 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge8 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogH4 = N3.frac (58023635606422776035414420) (521465556467469768303204099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57940617385274418700356011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9224246794261926117601 : Int) * (1 : Int) * (57940617385274418700356011 : Int) = (9224246794261926117601 : Int) * 5267328853206765336396001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH5) = N3.frac (9224246794261926117601) (57940617385274418700356011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57940617385274418700356011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521465556467469768303204099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57940617385274418700356011 + (9224246794261926117601 : Int) * 9) * (521465556467469768303204099 : Int) = (58023635606422776035414420 : Int) * 9 * 57940617385274418700356011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH5)) = N3.frac (58023635606422776035414420) (521465556467469768303204099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521465556467469768303204099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521465556467469768303204099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58023635606422776035414420 : Int) * 521465556467469768303204099 = (58023635606422776035414420 : Int) * 521465556467469768303204099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH5)) = q11EdgeS001G038082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 4 1 q11EdgeS001G038082F03LogH5 q11EdgeS001G038082F03LogH4 q11EdgeS001G038082F03LogH5_exact hBridge32
theorem q11EdgeS001G038082F03LogH3_exact : hsum (q11EdgeS001G038082F03LogY ^ 2) 3 3 = q11EdgeS001G038082F03LogH3 := by
  have hBridge1 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt2 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge6 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge8 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogH3 = N3.frac (2750477141877763039793413203250229112377545228853039) (19227114000742376873834312311852079616869045732856693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F03LogH4 = N3.frac (58023635606422776035414420) (521465556467469768303204099) := rfl
  have hInt19 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521465556467469768303204099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2746730571534625267690616044550297088124149390408099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9224246794261926117601 : Int) * (58023635606422776035414420 : Int) * (2746730571534625267690616044550297088124149390408099 : Int) = (535224334733967443256736957133146321913691206420 : Int) * 5267328853206765336396001 * 521465556467469768303204099 := rfl
  have hBridge23 : ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH4) = N3.frac (535224334733967443256736957133146321913691206420) (2746730571534625267690616044550297088124149390408099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2746730571534625267690616044550297088124149390408099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19227114000742376873834312311852079616869045732856693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2746730571534625267690616044550297088124149390408099 + (535224334733967443256736957133146321913691206420 : Int) * 7) * (19227114000742376873834312311852079616869045732856693 : Int) = (2750477141877763039793413203250229112377545228853039 : Int) * 7 * 2746730571534625267690616044550297088124149390408099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH4)) = N3.frac (2750477141877763039793413203250229112377545228853039) (19227114000742376873834312311852079616869045732856693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19227114000742376873834312311852079616869045732856693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19227114000742376873834312311852079616869045732856693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2750477141877763039793413203250229112377545228853039 : Int) * 19227114000742376873834312311852079616869045732856693 = (2750477141877763039793413203250229112377545228853039 : Int) * 19227114000742376873834312311852079616869045732856693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH4)) = q11EdgeS001G038082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 3 2 q11EdgeS001G038082F03LogH4 q11EdgeS001G038082F03LogH3 q11EdgeS001G038082F03LogH4_exact hBridge32
theorem q11EdgeS001G038082F03LogH2_exact : hsum (q11EdgeS001G038082F03LogY ^ 2) 2 4 = q11EdgeS001G038082F03LogH2 := by
  have hBridge1 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt2 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge6 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge8 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogH2 = N3.frac (101402387739799369124930314274228185697186972359942786222622524465008132481888) (506377661700030429108175860783982780059459018226695020211881841736254156423465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F03LogH3 = N3.frac (2750477141877763039793413203250229112377545228853039) (19227114000742376873834312311852079616869045732856693) := rfl
  have hInt19 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19227114000742376873834312311852079616869045732856693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101275532340006085821635172156796556011891803645339004042376368347250831284693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9224246794261926117601 : Int) * (2750477141877763039793413203250229112377545228853039 : Int) * (101275532340006085821635172156796556011891803645339004042376368347250831284693 : Int) = (25371079958656660659028423486325937059033742920756436049231223551460239439 : Int) * 5267328853206765336396001 * 19227114000742376873834312311852079616869045732856693 := rfl
  have hBridge23 : ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH3) = N3.frac (25371079958656660659028423486325937059033742920756436049231223551460239439) (101275532340006085821635172156796556011891803645339004042376368347250831284693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101275532340006085821635172156796556011891803645339004042376368347250831284693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (506377661700030429108175860783982780059459018226695020211881841736254156423465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101275532340006085821635172156796556011891803645339004042376368347250831284693 + (25371079958656660659028423486325937059033742920756436049231223551460239439 : Int) * 5) * (506377661700030429108175860783982780059459018226695020211881841736254156423465 : Int) = (101402387739799369124930314274228185697186972359942786222622524465008132481888 : Int) * 5 * 101275532340006085821635172156796556011891803645339004042376368347250831284693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH3)) = N3.frac (101402387739799369124930314274228185697186972359942786222622524465008132481888) (506377661700030429108175860783982780059459018226695020211881841736254156423465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (506377661700030429108175860783982780059459018226695020211881841736254156423465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (506377661700030429108175860783982780059459018226695020211881841736254156423465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101402387739799369124930314274228185697186972359942786222622524465008132481888 : Int) * 506377661700030429108175860783982780059459018226695020211881841736254156423465 = (101402387739799369124930314274228185697186972359942786222622524465008132481888 : Int) * 506377661700030429108175860783982780059459018226695020211881841736254156423465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH3)) = q11EdgeS001G038082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 2 3 q11EdgeS001G038082F03LogH3 q11EdgeS001G038082F03LogH2 q11EdgeS001G038082F03LogH3_exact hBridge32
theorem q11EdgeS001G038082F03LogH1_exact : hsum (q11EdgeS001G038082F03LogY ^ 2) 1 5 = q11EdgeS001G038082F03LogH1 := by
  have hBridge1 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt2 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge6 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge8 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogH1 = N3.frac (890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843) (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F03LogH2 = N3.frac (101402387739799369124930314274228185697186972359942786222622524465008132481888) (506377661700030429108175860783982780059459018226695020211881841736254156423465) := rfl
  have hInt19 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (506377661700030429108175860783982780059459018226695020211881841736254156423465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9224246794261926117601 : Int) * (101402387739799369124930314274228185697186972359942786222622524465008132481888 : Int) * (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) = (935360650039349170590017927063023884699234965340199120934688702294316061139635866784944384290510688 : Int) * 5267328853206765336396001 * 506377661700030429108175860783982780059459018226695020211881841736254156423465 := rfl
  have hBridge23 : ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH2) = N3.frac (935360650039349170590017927063023884699234965340199120934688702294316061139635866784944384290510688) (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 + (935360650039349170590017927063023884699234965340199120934688702294316061139635866784944384290510688 : Int) * 3) * (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) = (890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843 : Int) * 3 * 2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH2)) = N3.frac (890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843) (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843 : Int) * 2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 = (890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843 : Int) * 2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH2)) = q11EdgeS001G038082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 1 4 q11EdgeS001G038082F03LogH2 q11EdgeS001G038082F03LogH1 q11EdgeS001G038082F03LogH2_exact hBridge32
theorem q11EdgeS001G038082F03LogH0_exact : hsum (q11EdgeS001G038082F03LogY ^ 2) 0 6 = q11EdgeS001G038082F03LogH0 := by
  have hBridge1 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt2 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge6 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge8 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082F03LogH0 = N3.frac (14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108) (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082F03LogH1 = N3.frac (890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843) (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465) := rfl
  have hInt19 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9224246794261926117601 : Int) * (890021250014020901765354335594140893825265139718690093641488671737153359117244074526564171453320031843 : Int) * (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) = (8209775662266824568756620131992918493264262529212728809883024983183569547689704240268272083375018879954326091084398682768643 : Int) * 5267328853206765336396001 * 2667257668091944657784292953001233609821697714260049683561661949104577129168313315979337681207088563465 := rfl
  have hBridge23 : ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH1) = N3.frac (8209775662266824568756620131992918493264262529212728809883024983183569547689704240268272083375018879954326091084398682768643) (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 + (8209775662266824568756620131992918493264262529212728809883024983183569547689704240268272083375018879954326091084398682768643 : Int) * 1) * (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) = (14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108 : Int) * 1 * 14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH1)) = N3.frac (14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108) (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108 : Int) * 14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 = (14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108 : Int) * 14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082F03LogY ^ 2) * q11EdgeS001G038082F03LogH1)) = q11EdgeS001G038082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 0 5 q11EdgeS001G038082F03LogH1 q11EdgeS001G038082F03LogH0 q11EdgeS001G038082F03LogH1_exact hBridge32
theorem q11EdgeS001G038082F03LogP0_exact : (q11EdgeS001G038082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F03LogP0 := by
  have hBridge1 : q11EdgeS001G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082F03LogP1_exact : (q11EdgeS001G038082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F03LogP1 := by
  have hBridge1 : q11EdgeS001G038082F03LogP1 = N3.frac (9224246794261926117601) (5267328853206765336396001) := rfl
  have hBridge2 : q11EdgeS001G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt4 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge8 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge10 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9224246794261926117601 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 1 * 5267328853206765336396001 := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogP0 * (q11EdgeS001G038082F03LogY ^ 2)) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9224246794261926117601 : Int) * 5267328853206765336396001 = (9224246794261926117601 : Int) * 5267328853206765336396001 := rfl
  have hBridge19 : (q11EdgeS001G038082F03LogP0 * (q11EdgeS001G038082F03LogY ^ 2)) = q11EdgeS001G038082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 0 q11EdgeS001G038082F03LogP0 q11EdgeS001G038082F03LogP1 q11EdgeS001G038082F03LogP0_exact hBridge19
theorem q11EdgeS001G038082F03LogP2_exact : (q11EdgeS001G038082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F03LogP2 := by
  have hBridge1 : q11EdgeS001G038082F03LogP2 = N3.frac (85086728921451420737160387733469532881995201) (27744753247824497653440566106568657455799488792001) := rfl
  have hBridge2 : q11EdgeS001G038082F03LogP1 = N3.frac (9224246794261926117601) (5267328853206765336396001) := rfl
  have hBridge3 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt4 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge8 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge10 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge9.trans hBridge8
  have hInt11 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27744753247824497653440566106568657455799488792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9224246794261926117601 : Int) * (9224246794261926117601 : Int) * (27744753247824497653440566106568657455799488792001 : Int) = (85086728921451420737160387733469532881995201 : Int) * 5267328853206765336396001 * 5267328853206765336396001 := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogP1 * (q11EdgeS001G038082F03LogY ^ 2)) = N3.frac (85086728921451420737160387733469532881995201) (27744753247824497653440566106568657455799488792001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27744753247824497653440566106568657455799488792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27744753247824497653440566106568657455799488792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85086728921451420737160387733469532881995201 : Int) * 27744753247824497653440566106568657455799488792001 = (85086728921451420737160387733469532881995201 : Int) * 27744753247824497653440566106568657455799488792001 := rfl
  have hBridge19 : (q11EdgeS001G038082F03LogP1 * (q11EdgeS001G038082F03LogY ^ 2)) = q11EdgeS001G038082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 1 q11EdgeS001G038082F03LogP1 q11EdgeS001G038082F03LogP2 q11EdgeS001G038082F03LogP1_exact hBridge19
theorem q11EdgeS001G038082F03LogP3_exact : (q11EdgeS001G038082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F03LogP3 := by
  have hBridge1 : q11EdgeS001G038082F03LogP3 = N3.frac (784860986487931782127261315933863267011697311861035605472643632801) (146140739307368089208708762131019561344721217381441564274713374238457188001) := rfl
  have hBridge2 : q11EdgeS001G038082F03LogP2 = N3.frac (85086728921451420737160387733469532881995201) (27744753247824497653440566106568657455799488792001) := rfl
  have hBridge3 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt4 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge8 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge10 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge9.trans hBridge8
  have hInt11 : (27744753247824497653440566106568657455799488792001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146140739307368089208708762131019561344721217381441564274713374238457188001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85086728921451420737160387733469532881995201 : Int) * (9224246794261926117601 : Int) * (146140739307368089208708762131019561344721217381441564274713374238457188001 : Int) = (784860986487931782127261315933863267011697311861035605472643632801 : Int) * 27744753247824497653440566106568657455799488792001 * 5267328853206765336396001 := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogP2 * (q11EdgeS001G038082F03LogY ^ 2)) = N3.frac (784860986487931782127261315933863267011697311861035605472643632801) (146140739307368089208708762131019561344721217381441564274713374238457188001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146140739307368089208708762131019561344721217381441564274713374238457188001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146140739307368089208708762131019561344721217381441564274713374238457188001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (784860986487931782127261315933863267011697311861035605472643632801 : Int) * 146140739307368089208708762131019561344721217381441564274713374238457188001 = (784860986487931782127261315933863267011697311861035605472643632801 : Int) * 146140739307368089208708762131019561344721217381441564274713374238457188001 := rfl
  have hBridge19 : (q11EdgeS001G038082F03LogP2 * (q11EdgeS001G038082F03LogY ^ 2)) = q11EdgeS001G038082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 2 q11EdgeS001G038082F03LogP2 q11EdgeS001G038082F03LogP3 q11EdgeS001G038082F03LogP2_exact hBridge19
theorem q11EdgeS001G038082F03LogP4_exact : (q11EdgeS001G038082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F03LogP4 := by
  have hBridge1 : q11EdgeS001G038082F03LogP4 = N3.frac (7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401) (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001) := rfl
  have hBridge2 : q11EdgeS001G038082F03LogP3 = N3.frac (784860986487931782127261315933863267011697311861035605472643632801) (146140739307368089208708762131019561344721217381441564274713374238457188001) := rfl
  have hBridge3 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt4 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge8 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge10 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge9.trans hBridge8
  have hInt11 : (146140739307368089208708762131019561344721217381441564274713374238457188001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (784860986487931782127261315933863267011697311861035605472643632801 : Int) * (9224246794261926117601 : Int) * (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 : Int) = (7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401 : Int) * 146140739307368089208708762131019561344721217381441564274713374238457188001 * 5267328853206765336396001 := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogP3 * (q11EdgeS001G038082F03LogY ^ 2)) = N3.frac (7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401) (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401 : Int) * 769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 = (7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401 : Int) * 769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 := rfl
  have hBridge19 : (q11EdgeS001G038082F03LogP3 * (q11EdgeS001G038082F03LogY ^ 2)) = q11EdgeS001G038082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 3 q11EdgeS001G038082F03LogP3 q11EdgeS001G038082F03LogP4 q11EdgeS001G038082F03LogP3_exact hBridge19
theorem q11EdgeS001G038082F03LogP5_exact : (q11EdgeS001G038082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F03LogP5 := by
  have hBridge1 : q11EdgeS001G038082F03LogP5 = N3.frac (66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001) (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001) := rfl
  have hBridge2 : q11EdgeS001G038082F03LogP4 = N3.frac (7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401) (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001) := rfl
  have hBridge3 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt4 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge8 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge10 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge9.trans hBridge8
  have hInt11 : (769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7239751438552557652025371585435889914152365974646135751250011068737813385347398587030401 : Int) * (9224246794261926117601 : Int) * (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 : Int) = (66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001 : Int) * 769771332782668010904557850794006813801355761691212029887925526437107396585371808363445218241584001 * 5267328853206765336396001 := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogP4 * (q11EdgeS001G038082F03LogY ^ 2)) = N3.frac (66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001) (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001 : Int) * 4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 = (66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001 : Int) * 4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 := rfl
  have hBridge19 : (q11EdgeS001G038082F03LogP4 * (q11EdgeS001G038082F03LogY ^ 2)) = q11EdgeS001G038082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 4 q11EdgeS001G038082F03LogP4 q11EdgeS001G038082F03LogP5 q11EdgeS001G038082F03LogP4_exact hBridge19
theorem q11EdgeS001G038082F03LogP6_exact : (q11EdgeS001G038082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F03LogP6 := by
  have hBridge1 : q11EdgeS001G038082F03LogP6 = N3.frac (616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601) (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001) := rfl
  have hBridge2 : q11EdgeS001G038082F03LogP5 = N3.frac (66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001) (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001) := rfl
  have hBridge3 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hInt4 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge8 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge10 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge9.trans hBridge8
  have hInt11 : (4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66781253998321597908891527594399434546879501789644665392464250830411409628303800196061401057330340045688188001 : Int) * (9224246794261926117601 : Int) * (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 : Int) = (616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601 : Int) * 4054638751537574020728502580499342932751556313188117455163138548309890698758236394043242329325176515041527968007874841980001 * 5267328853206765336396001 := rfl
  have hBridge15 : (q11EdgeS001G038082F03LogP5 * (q11EdgeS001G038082F03LogY ^ 2)) = N3.frac (616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601) (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601 : Int) * 21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 = (616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601 : Int) * 21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 := rfl
  have hBridge19 : (q11EdgeS001G038082F03LogP5 * (q11EdgeS001G038082F03LogY ^ 2)) = q11EdgeS001G038082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03LogY ^ 2) 5 q11EdgeS001G038082F03LogP5 q11EdgeS001G038082F03LogP6 q11EdgeS001G038082F03LogP5_exact hBridge19
def q11EdgeS001G038082F03LogPositive : QI := ⟨((3902694477105 : Rat) / 1099511627776), ((3902694477107 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082F03LogPositive_exact : logPos q11EdgeS001G038082F03LogArgument q11EdgeS001G038082F03LogK = q11EdgeS001G038082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082F03LogArgument q11EdgeS001G038082F03LogK q11EdgeS001G038082F03LogDown q11EdgeS001G038082F03LogUp q11EdgeS001G038082F03LogY q11EdgeS001G038082F03LogH0 q11EdgeS001G038082F03LogP6 q11EdgeS001G038082F03LogPositive
    q11EdgeS001G038082F03LogDown_exact q11EdgeS001G038082F03LogUp_exact q11EdgeS001G038082F03LogY_exact q11EdgeS001G038082F03LogH0_exact q11EdgeS001G038082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F03LogDown = N3.frac (1195554570225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082F03LogUp = N3.frac (597777285113) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082F03LogY = N3.frac (96042942449) (2295066198001) := rfl
  have hBridge7 : q11EdgeS001G038082F03LogH0 = N3.frac (14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108) (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465) := rfl
  have hBridge8 : q11EdgeS001G038082F03LogP6 = N3.frac (616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601) (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1195554570225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195554570224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2295066198001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295066198000 rfl
  have hInt15 : (0 : Int) * 2295066198001 ≤ (96042942449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96042942449 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G038082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96042942449 : Int) * (14057533049739960806393018061562216180477406887726039710950158094876954840744978809600102943195111643498848735238370726143472108 : Int) * (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 : Int) = (1350126837671090510143920264962037467654488187062628236437474629013718855506041960096147215677763623754689734076255277947523831385680712492 : Int) * 2295066198001 * 14049323274077693981824261441430223261984142625196826982140275069893771271197289105359834671111736624618894409147286327460703465 := rfl
  have hBridge21 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0) = N3.frac (1350126837671090510143920264962037467654488187062628236437474629013718855506041960096147215677763623754689734076255277947523831385680712492) (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1350126837671090510143920264962037467654488187062628236437474629013718855506041960096147215677763623754689734076255277947523831385680712492 : Int) * (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 : Int) = (2700253675342181020287840529924074935308976374125256472874949258027437711012083920192294431355527247509379468152510555895047662771361424984 : Int) * 1 * 32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) = N3.frac (2700253675342181020287840529924074935308976374125256472874949258027437711012083920192294431355527247509379468152510555895047662771361424984) (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49015994296138449421756393780519180521042804963255563273010026899735555783999936803913721669427841641682888499745710574754628505762538518518022529395613772574001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96042942449 : Int) * (616006768110809435480356411816904074414709290009540929678971876073623169147096761402051234998536384755728214081805762837326523105601 : Int) * (49015994296138449421756393780519180521042804963255563273010026899735555783999936803913721669427841641682888499745710574754628505762538518518022529395613772574001 : Int) = (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849 : Int) * 2295066198001 * 21357115685304120498432389731017574827840232688759996734665544885952300639963494640459934208306170046026089540141309895765580525475881257344258376001 := rfl
  have hBridge31 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) = N3.frac (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849) (49015994296138449421756393780519180521042804963255563273010026899735555783999936803913721669427841641682888499745710574754628505762538518518022529395613772574001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2295066198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (96042942449 : Int) * (96042942449 : Int) * (5267328853206765336396001 : Int) = (9224246794261926117601 : Int) * 2295066198001 * 2295066198001 := rfl
  have hBridge36 : (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) = N3.frac (9224246794261926117601) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G038082F03LogY ^ 2) = (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogY) := pow_two q11EdgeS001G038082F03LogY
  have hBridge38 : (q11EdgeS001G038082F03LogY ^ 2) = N3.frac (9224246794261926117601) (5267328853206765336396001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5267328853206765336396001 - (9224246794261926117601 : Int) * 1) * (5267328853206765336396001 : Int) = (5258104606412503410278400 : Int) * 1 * 5267328853206765336396001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2)) = N3.frac (5258104606412503410278400) (5267328853206765336396001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49015994296138449421756393780519180521042804963255563273010026899735555783999936803913721669427841641682888499745710574754628505762538518518022529395613772574001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5267328853206765336396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48930156551647054234961537597208155691235746248709737332037879546245090215753692416249069186808558820161838312248690196853927831199387851247176712745856165478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5258104606412503410278400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849 : Int) * 5267328853206765336396001 * (48930156551647054234961537597208155691235746248709737332037879546245090215753692416249069186808558820161838312248690196853927831199387851247176712745856165478400 : Int) = (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849 : Int) * 49015994296138449421756393780519180521042804963255563273010026899735555783999936803913721669427841641682888499745710574754628505762538518518022529395613772574001 * (5258104606412503410278400 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))) = N3.frac (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849) (48930156551647054234961537597208155691235746248709737332037879546245090215753692416249069186808558820161838312248690196853927831199387851247176712745856165478400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48930156551647054234961537597208155691235746248709737332037879546245090215753692416249069186808558820161838312248690196853927831199387851247176712745856165478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849 : Int) * (24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 : Int) = (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849 : Int) * 1 * 48930156551647054234961537597208155691235746248709737332037879546245090215753692416249069186808558820161838312248690196853927831199387851247176712745856165478400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2)))) = N3.frac (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849) (24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G038082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G038082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G038082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G038082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((597777285113 : Int) * 1099511627776 - (1195554570225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G038082F03LogUp - q11EdgeS001G038082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195554570225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1195554570225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1195554570225 : Int) = (1 : Int) * 1099511627776 * (1195554570225 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G038082F03LogUp - q11EdgeS001G038082F03LogDown) / q11EdgeS001G038082F03LogDown) = N3.frac (1) (1195554570225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2700253675342181020287840529924074935308976374125256472874949258027437711012083920192294431355527247509379468152510555895047662771361424984 : Int) * 24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 - (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849 : Int) * 32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465) * (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) = (473273876293300469618546869417736317065272673917027946614267719439667376621498908211923508052939596242694536289293066915109436822271522872182164157868081991219401 : Int) * 32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 * 24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) = N3.frac (473273876293300469618546869417736317065272673917027946614267719439667376621498908211923508052939596242694536289293066915109436822271522872182164157868081991219401) (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G038082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((473273876293300469618546869417736317065272673917027946614267719439667376621498908211923508052939596242694536289293066915109436822271522872182164157868081991219401 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200) * (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 : Int) = (76521485938506661974229356763363349451585089149132944111202127601619945081844827713444044102966991999060131968787991231354558859861313727794711153017216722920025501055838999393 : Int) * 5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) + ((q11EdgeS001G038082F03LogK : Rat) * L2.lo)) = N3.frac (76521485938506661974229356763363349451585089149132944111202127601619945081844827713444044102966991999060131968787991231354558859861313727794711153017216722920025501055838999393) (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2700253675342181020287840529924074935308976374125256472874949258027437711012083920192294431355527247509379468152510555895047662771361424984 : Int) * 24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 + (59163102577860959066646049530139061544365537699451990170067451939228550121307606670771491313513804600326925788144422258181894207652505592556849 : Int) * 32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465) * (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) = (473273876293300496951900260389499405855747556841274380111146136586486835192661704135513664097053878139123523132670792266149150944994606152217288093325665752483639 : Int) * 32244126951124454406746966504523086445614534374362204846189691834317422170338282986216214469642353642912550927189737747991766982150436773465 * 24465078275823527117480768798604077845617873124354868666018939773122545107876846208124534593404279410080919156124345098426963915599693925623588356372928082739200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) = N3.frac (473273876293300496951900260389499405855747556841274380111146136586486835192661704135513664097053878139123523132670792266149150944994606152217288093325665752483639) (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195554570225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((473273876293300496951900260389499405855747556841274380111146136586486835192661704135513664097053878139123523132670792266149150944994606152217288093325665752483639 : Int) * 1195554570225 + (1 : Int) * 5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200) * (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) = (473273876298027535953266505837275706327526000527192939949359375734786353029997992688631642266486346958137014971400208574892469159460870177496050476485915287652151 : Int) * 5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 * 1195554570225 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) + ((q11EdgeS001G038082F03LogUp - q11EdgeS001G038082F03LogDown) / q11EdgeS001G038082F03LogDown)) = N3.frac (473273876298027535953266505837275706327526000527192939949359375734786353029997992688631642266486346958137014971400208574892469159460870177496050476485915287652151) (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G038082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((473273876298027535953266505837275706327526000527192939949359375734786353029997992688631642266486346958137014971400208574892469159460870177496050476485915287652151 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200) * (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 : Int) = (76521485938524694301358632283032369391324101350718914811453822470675688679706121353255234417500776896238119319776337653086227309120167510044150505591128312658978116990633356447 : Int) * 5651433081715234764138057592477541982337728691725974661850375087591307919919551474076767491076388543728692325064723717736628664503529296819048910322146387112755200 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) + ((q11EdgeS001G038082F03LogUp - q11EdgeS001G038082F03LogDown) / q11EdgeS001G038082F03LogDown)) + ((q11EdgeS001G038082F03LogK : Rat) * L2.hi)) = N3.frac (76521485938524694301358632283032369391324101350718914811453822470675688679706121353255234417500776896238119319776337653086227309120167510044150505591128312658978116990633356447) (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902694477105 : Int) * 21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 ≤ (76521485938506661974229356763363349451585089149132944111202127601619945081844827713444044102966991999060131968787991231354558859861313727794711153017216722920025501055838999393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19681053921728408686310269937842828219099317522359067400442728112432118468996316260750028507500053523801208036665289067495830994324963940863350551378300549335544891980505939968 rfl
  have hInt114 : (76521485938506661974229356763363349451585089149132944111202127601619945081844827713444044102966991999060131968787991231354558859861313727794711153017216722920025501055838999393 : Int) * 1099511627776 < ((3902694477105 : Int)+1) * 21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1877452401953364553352120170180021750145558163241116703905931737083063720638203217387054512047937441960710317616036149700170686062644765874354337240727111464455108019494060031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) + ((q11EdgeS001G038082F03LogK : Rat) * L2.lo))) = N3.frac (3902694477105) 1099511627776 := root129_rdn_cert (3902694477105 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902694477107 : Int)-1) * 21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 < (76521485938524694301358632283032369391324101350718914811453822470675688679706121353255234417500776896238119319776337653086227309120167510044150505591128312658978116990633356447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17949300952545687261520298530862712625970535275542481674441883629478658453279496815780208330365723638774306247155721183243812214992672646058753048146962548334644292243393871871 rfl
  have hInt118 : (76521485938524694301358632283032369391324101350718914811453822470675688679706121353255234417500776896238119319776337653086227309120167510044150505591128312658978116990633356447 : Int) * 1099511627776 ≤ (3902694477107 : Int) * 21558506323681773239662390108022849969244875685600184104348659849515182189634519478137083019547990965761918354281325217196001680387608706737704888619027660800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3609205371136085978142091577160137343274340410057702429906776220036523736355022662356874689182267326987612107125604033952189465394936060678951840472065112465355707756606128128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) + ((q11EdgeS001G038082F03LogUp - q11EdgeS001G038082F03LogDown) / q11EdgeS001G038082F03LogDown)) + ((q11EdgeS001G038082F03LogK : Rat) * L2.hi))) = N3.frac (3902694477107) 1099511627776 := root129_rup_cert (3902694477107 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G038082F03LogPositive.lo = N3.frac (3902694477105) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G038082F03LogPositive.hi = N3.frac (3902694477107) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902694477105 : Int) * 1099511627776 = (3902694477105 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) + ((q11EdgeS001G038082F03LogK : Rat) * L2.lo))) = q11EdgeS001G038082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902694477107 : Int) * 1099511627776 = (3902694477107 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082F03LogY * q11EdgeS001G038082F03LogP6) / ((1 : Rat) - (q11EdgeS001G038082F03LogY ^ 2))))) + ((q11EdgeS001G038082F03LogUp - q11EdgeS001G038082F03LogDown) / q11EdgeS001G038082F03LogDown)) + ((q11EdgeS001G038082F03LogK : Rat) * L2.hi))) = q11EdgeS001G038082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G038082F03LogValue : QI := ⟨((3902694477105 : Rat) / 1099511627776), ((3902694477107 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082F03LogValue_exact : logI q11EdgeS001G038082F03LogArgument = q11EdgeS001G038082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082F03LogArgument q11EdgeS001G038082F03LogK q11EdgeS001G038082F03LogPositive q11EdgeS001G038082F03LogValue q11EdgeS001G038082F03LogK_exact q11EdgeS001G038082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F03LogArgument = N3.frac (54763374562809009881400245900761568278215481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (54763374562809009881400245900761568278215481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54763374562809009881400245900761568278215480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F03LogPositive.lo = N3.frac (3902694477105) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082F03LogPositive.hi = N3.frac (3902694477107) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082F03LogValue.lo = N3.frac (3902694477105) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082F03LogValue.hi = N3.frac (3902694477107) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902694477105 : Int) * 1099511627776 = (3902694477105 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082F03LogPositive.lo = q11EdgeS001G038082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902694477107 : Int) * 1099511627776 = (3902694477107 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082F03LogPositive.hi = q11EdgeS001G038082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082F03AtanMagnitude : Rat := ((7398215930623865065941 : Rat) / 172556097175000000000)
def q11EdgeS001G038082F03AtanReduced : Rat := ((172556097175000000000 : Rat) / 7398215930623865065941)
def q11EdgeS001G038082F03AtanRatio : Rat := ((172556097175000000000 : Rat) / 7398215930623865065941)
def q11EdgeS001G038082F03AtanDown : Rat := ((25645025377 : Rat) / 1099511627776)
def q11EdgeS001G038082F03AtanUp : Rat := ((12822512689 : Rat) / 549755813888)
def q11EdgeS001G038082F03AtanIndex : Nat := 0
theorem q11EdgeS001G038082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082F03AtanArgument = q11EdgeS001G038082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082F03AtanArgument = N3.frac (7398215930623865065941) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (7398215930623865065941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7398215930623865065941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082F03AtanMagnitude = N3.frac (7398215930623865065941) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7398215930623865065941 : Int) * 172556097175000000000 = (7398215930623865065941 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082F03AtanArgument = q11EdgeS001G038082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082F03AtanMagnitude = q11EdgeS001G038082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G038082F03AtanMagnitude = N3.frac (7398215930623865065941) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (7398215930623865065941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7225659833448865065940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (7398215930623865065941 : Int) = (172556097175000000000 : Int) * 1 * (7398215930623865065941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082F03AtanMagnitude) = N3.frac (172556097175000000000) (7398215930623865065941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082F03AtanReduced = N3.frac (172556097175000000000) (7398215930623865065941) := rfl
  have hInt14 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 7398215930623865065941 = (172556097175000000000 : Int) * 7398215930623865065941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082F03AtanMagnitude) = q11EdgeS001G038082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082F03AtanIndex_exact : atIdx q11EdgeS001G038082F03AtanReduced = q11EdgeS001G038082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G038082F03AtanReduced = N3.frac (172556097175000000000) (7398215930623865065941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7398215930623865065941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7398215930623865065940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 7398215930623865065941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6017767153223865065940 rfl
  have hBridge13 : q11EdgeS001G038082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082F03AtanIndex]
theorem q11EdgeS001G038082F03AtanRatio_exact : (q11EdgeS001G038082F03AtanReduced - (q11EdgeS001G038082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082F03AtanReduced * ((q11EdgeS001G038082F03AtanIndex : Rat) / 4)) = q11EdgeS001G038082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G038082F03AtanReduced = N3.frac (172556097175000000000) (7398215930623865065941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 7398215930623865065941) * (7398215930623865065941 : Int) = (172556097175000000000 : Int) * 7398215930623865065941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082F03AtanReduced - ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (7398215930623865065941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7398215930623865065941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082F03AtanReduced * ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082F03AtanReduced * ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (7398215930623865065941 : Int) = (172556097175000000000 : Int) * 7398215930623865065941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F03AtanReduced - ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F03AtanReduced * ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (7398215930623865065941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082F03AtanRatio = N3.frac (172556097175000000000) (7398215930623865065941) := rfl
  have hInt35 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7398215930623865065941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 7398215930623865065941 = (172556097175000000000 : Int) * 7398215930623865065941 := rfl
  have hBridge38 : ((q11EdgeS001G038082F03AtanReduced - ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082F03AtanReduced * ((q11EdgeS001G038082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082F03AtanDown_exact : rdn q11EdgeS001G038082F03AtanRatio = q11EdgeS001G038082F03AtanDown := by
  have hBridge1 : q11EdgeS001G038082F03AtanRatio = N3.frac (172556097175000000000) (7398215930623865065941) := rfl
  have hInt2 : 0 < (7398215930623865065941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25645025377 : Int) * 7398215930623865065941 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2183194074919276615243 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((25645025377 : Int)+1) * 7398215930623865065941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5215021855704588450697 rfl
  have hBridge5 : (rdn q11EdgeS001G038082F03AtanRatio) = N3.frac (25645025377) 1099511627776 := root129_rdn_cert (25645025377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25645025377 : Int) * 1099511627776 = (25645025377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082F03AtanRatio) = q11EdgeS001G038082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082F03AtanUp_exact : rup q11EdgeS001G038082F03AtanRatio = q11EdgeS001G038082F03AtanUp := by
  have hBridge1 : q11EdgeS001G038082F03AtanRatio = N3.frac (172556097175000000000) (7398215930623865065941) := rfl
  have hInt2 : 0 < (7398215930623865065941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25645025378 : Int)-1) * 7398215930623865065941 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183194074919276615242 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (25645025378 : Int) * 7398215930623865065941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5215021855704588450698 rfl
  have hBridge5 : (rup q11EdgeS001G038082F03AtanRatio) = N3.frac (25645025378) 1099511627776 := root129_rup_cert (25645025378 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082F03AtanUp = N3.frac (12822512689) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25645025378 : Int) * 549755813888 = (12822512689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082F03AtanRatio) = q11EdgeS001G038082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082F03AtanH0 : Rat := ((8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G038082F03AtanH1 : Rat := ((2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G038082F03AtanH2 : Rat := ((1223949432087383432727114602062180871613776301640771410791081756968909649413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G038082F03AtanH3 : Rat := ((144627468877006324081643806631424405029591620740799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G038082F03AtanH4 : Rat := ((13292265009821638155838775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082F03AtanP1 : Rat := ((657667326586973992129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082F03AtanP2 : Rat := ((432526312460057508014587421543855353952641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082F03AtanP3 : Rat := ((284458423594128199427692468856223933955282294667278007372762689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082F03AtanP4 : Rat := ((187079010970295298710572789964498374620616875351102072275457022680674424582070874881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082F03AtanP5 : Rat := ((123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082F03AtanP6 : Rat := ((80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082F03AtanH6_exact : hsum (-q11EdgeS001G038082F03AtanDown ^ 2) 6 0 = q11EdgeS001G038082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge8 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (-657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082F03AtanH5_exact : hsum (-q11EdgeS001G038082F03AtanDown ^ 2) 5 1 = q11EdgeS001G038082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge8 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (-657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-657667326586973992129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH6)) = q11EdgeS001G038082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F03AtanDown ^ 2) 5 0 q11EdgeS001G038082F03AtanH6 q11EdgeS001G038082F03AtanH5 q11EdgeS001G038082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f3ef6546f1da5e8b : q11EdgeS001G038082F03AtanH4 = N3.frac (13292265009821638155838775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanH4_exact : hsum (-q11EdgeS001G038082F03AtanDown ^ 2) 4 2 = q11EdgeS001G038082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge8 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (-657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F03AtanH4 = N3.frac (13292265009821638155838775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3ef6546f1da5e8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-657667326586973992129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-657667326586973992129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH5) = N3.frac (-657667326586973992129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-657667326586973992129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292265009821638155838775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH5)) = N3.frac (13292265009821638155838775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292265009821638155838775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292265009821638155838775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH5)) = q11EdgeS001G038082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F03AtanDown ^ 2) 4 1 q11EdgeS001G038082F03AtanH5 q11EdgeS001G038082F03AtanH4 q11EdgeS001G038082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a388db57b5418c7 : q11EdgeS001G038082F03AtanH3 = N3.frac (144627468877006324081643806631424405029591620740799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanH3_exact : hsum (-q11EdgeS001G038082F03AtanDown ^ 2) 3 3 = q11EdgeS001G038082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge8 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (-657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F03AtanH3 = N3.frac (144627468877006324081643806631424405029591620740799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a388db57b5418c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F03AtanH4 = N3.frac (13292265009821638155838775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3ef6546f1da5e8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-657667326586973992129 : Int) * (13292265009821638155838775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8741888393294974360141686783944845192243001975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH4) = N3.frac (-8741888393294974360141686783944845192243001975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8741888393294974360141686783944845192243001975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144627468877006324081643806631424405029591620740799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH4)) = N3.frac (144627468877006324081643806631424405029591620740799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144627468877006324081643806631424405029591620740799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144627468877006324081643806631424405029591620740799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH4)) = q11EdgeS001G038082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F03AtanDown ^ 2) 3 2 q11EdgeS001G038082F03AtanH4 q11EdgeS001G038082F03AtanH3 q11EdgeS001G038082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f9aa6c8e2462045 : q11EdgeS001G038082F03AtanH2 = N3.frac (1223949432087383432727114602062180871613776301640771410791081756968909649413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanH2_exact : hsum (-q11EdgeS001G038082F03AtanDown ^ 2) 2 4 = q11EdgeS001G038082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge8 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (-657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F03AtanH2 = N3.frac (1223949432087383432727114602062180871613776301640771410791081756968909649413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9aa6c8e2462045
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F03AtanH3 = N3.frac (144627468877006324081643806631424405029591620740799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a388db57b5418c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-657667326586973992129 : Int) * (144627468877006324081643806631424405029591620740799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-95116760807381534822113190532331970934007778806505437438268105375171071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH3) = N3.frac (-95116760807381534822113190532331970934007778806505437438268105375171071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-95116760807381534822113190532331970934007778806505437438268105375171071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223949432087383432727114602062180871613776301640771410791081756968909649413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH3)) = N3.frac (1223949432087383432727114602062180871613776301640771410791081756968909649413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223949432087383432727114602062180871613776301640771410791081756968909649413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223949432087383432727114602062180871613776301640771410791081756968909649413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH3)) = q11EdgeS001G038082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F03AtanDown ^ 2) 2 3 q11EdgeS001G038082F03AtanH3 q11EdgeS001G038082F03AtanH2 q11EdgeS001G038082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39114dc0efb9fc25 : q11EdgeS001G038082F03AtanH1 = N3.frac (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanH1_exact : hsum (-q11EdgeS001G038082F03AtanDown ^ 2) 1 5 = q11EdgeS001G038082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge8 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (-657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F03AtanH1 = N3.frac (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39114dc0efb9fc25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F03AtanH2 = N3.frac (1223949432087383432727114602062180871613776301640771410791081756968909649413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9aa6c8e2462045
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-657667326586973992129 : Int) * (1223949432087383432727114602062180871613776301640771410791081756968909649413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-804951550878554544854696171115558946998309087165454636719475171616297323143509443090258411470277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH2) = N3.frac (-804951550878554544854696171115558946998309087165454636719475171616297323143509443090258411470277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-804951550878554544854696171115558946998309087165454636719475171616297323143509443090258411470277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH2)) = N3.frac (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH2)) = q11EdgeS001G038082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F03AtanDown ^ 2) 1 4 q11EdgeS001G038082F03AtanH2 q11EdgeS001G038082F03AtanH1 q11EdgeS001G038082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf02ff3d3be36a42 : q11EdgeS001G038082F03AtanH0 = N3.frac (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanH0_exact : hsum (-q11EdgeS001G038082F03AtanDown ^ 2) 0 6 = q11EdgeS001G038082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge8 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (-657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082F03AtanH0 = N3.frac (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf02ff3d3be36a42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082F03AtanH1 = N3.frac (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39114dc0efb9fc25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-657667326586973992129 : Int) * (2466260074937772590621395374454717133419125414234768494652113581863047485953496325833430952000275003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1621978670152515037884656853078597392966321590776901695860003706570219434491752921137718046027437931472126374416757451387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH1) = N3.frac (-1621978670152515037884656853078597392966321590776901695860003706570219434491752921137718046027437931472126374416757451387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1621978670152515037884656853078597392966321590776901695860003706570219434491752921137718046027437931472126374416757451387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH1)) = N3.frac (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082F03AtanDown ^ 2)) * q11EdgeS001G038082F03AtanH1)) = q11EdgeS001G038082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082F03AtanDown ^ 2) 0 5 q11EdgeS001G038082F03AtanH1 q11EdgeS001G038082F03AtanH0 q11EdgeS001G038082F03AtanH1_exact hBridge33
theorem q11EdgeS001G038082F03AtanP0_exact : (q11EdgeS001G038082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_47d7787562ac07ad : q11EdgeS001G038082F03AtanP1 = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanP1_exact : (q11EdgeS001G038082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G038082F03AtanP1 = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47d7787562ac07ad
  have hBridge2 : q11EdgeS001G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge10 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (657667326586973992129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03AtanP0 * (q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (657667326586973992129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (657667326586973992129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F03AtanP0 * (q11EdgeS001G038082F03AtanDown ^ 2)) = q11EdgeS001G038082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03AtanDown ^ 2) 0 q11EdgeS001G038082F03AtanP0 q11EdgeS001G038082F03AtanP1 q11EdgeS001G038082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fbbe181f6b13a375 : q11EdgeS001G038082F03AtanP2 = N3.frac (432526312460057508014587421543855353952641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanP2_exact : (q11EdgeS001G038082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G038082F03AtanP2 = N3.frac (432526312460057508014587421543855353952641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fbbe181f6b13a375
  have hBridge2 : q11EdgeS001G038082F03AtanP1 = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47d7787562ac07ad
  have hBridge3 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge10 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (657667326586973992129 : Int) * (657667326586973992129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (432526312460057508014587421543855353952641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03AtanP1 * (q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (432526312460057508014587421543855353952641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (432526312460057508014587421543855353952641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (432526312460057508014587421543855353952641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F03AtanP1 * (q11EdgeS001G038082F03AtanDown ^ 2)) = q11EdgeS001G038082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03AtanDown ^ 2) 1 q11EdgeS001G038082F03AtanP1 q11EdgeS001G038082F03AtanP2 q11EdgeS001G038082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da3f2ec2e9057f68 : q11EdgeS001G038082F03AtanP3 = N3.frac (284458423594128199427692468856223933955282294667278007372762689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanP3_exact : (q11EdgeS001G038082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G038082F03AtanP3 = N3.frac (284458423594128199427692468856223933955282294667278007372762689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da3f2ec2e9057f68
  have hBridge2 : q11EdgeS001G038082F03AtanP2 = N3.frac (432526312460057508014587421543855353952641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fbbe181f6b13a375
  have hBridge3 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge10 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (432526312460057508014587421543855353952641 : Int) * (657667326586973992129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (284458423594128199427692468856223933955282294667278007372762689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03AtanP2 * (q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (284458423594128199427692468856223933955282294667278007372762689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284458423594128199427692468856223933955282294667278007372762689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (284458423594128199427692468856223933955282294667278007372762689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F03AtanP2 * (q11EdgeS001G038082F03AtanDown ^ 2)) = q11EdgeS001G038082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03AtanDown ^ 2) 2 q11EdgeS001G038082F03AtanP2 q11EdgeS001G038082F03AtanP3 q11EdgeS001G038082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a1ad7eb6daaf901a : q11EdgeS001G038082F03AtanP4 = N3.frac (187079010970295298710572789964498374620616875351102072275457022680674424582070874881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanP4_exact : (q11EdgeS001G038082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G038082F03AtanP4 = N3.frac (187079010970295298710572789964498374620616875351102072275457022680674424582070874881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1ad7eb6daaf901a
  have hBridge2 : q11EdgeS001G038082F03AtanP3 = N3.frac (284458423594128199427692468856223933955282294667278007372762689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da3f2ec2e9057f68
  have hBridge3 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge10 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284458423594128199427692468856223933955282294667278007372762689 : Int) * (657667326586973992129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (187079010970295298710572789964498374620616875351102072275457022680674424582070874881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03AtanP3 * (q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (187079010970295298710572789964498374620616875351102072275457022680674424582070874881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187079010970295298710572789964498374620616875351102072275457022680674424582070874881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (187079010970295298710572789964498374620616875351102072275457022680674424582070874881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F03AtanP3 * (q11EdgeS001G038082F03AtanDown ^ 2)) = q11EdgeS001G038082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03AtanDown ^ 2) 3 q11EdgeS001G038082F03AtanP3 q11EdgeS001G038082F03AtanP4 q11EdgeS001G038082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b5cd6d16b2960b3 : q11EdgeS001G038082F03AtanP5 = N3.frac (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanP5_exact : (q11EdgeS001G038082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G038082F03AtanP5 = N3.frac (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b5cd6d16b2960b3
  have hBridge2 : q11EdgeS001G038082F03AtanP4 = N3.frac (187079010970295298710572789964498374620616875351102072275457022680674424582070874881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1ad7eb6daaf901a
  have hBridge3 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge10 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (187079010970295298710572789964498374620616875351102072275457022680674424582070874881 : Int) * (657667326586973992129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03AtanP4 * (q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F03AtanP4 * (q11EdgeS001G038082F03AtanDown ^ 2)) = q11EdgeS001G038082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03AtanDown ^ 2) 4 q11EdgeS001G038082F03AtanP4 q11EdgeS001G038082F03AtanP5 q11EdgeS001G038082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90cc546631e6e2de : q11EdgeS001G038082F03AtanP6 = N3.frac (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanP6_exact : (q11EdgeS001G038082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G038082F03AtanP6 = N3.frac (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90cc546631e6e2de
  have hBridge2 : q11EdgeS001G038082F03AtanP5 = N3.frac (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b5cd6d16b2960b3
  have hBridge3 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25645025377 : Int) * (25645025377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (657667326586973992129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082F03AtanDown ^ 2) = (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanDown) := pow_two q11EdgeS001G038082F03AtanDown
  have hBridge10 : (q11EdgeS001G038082F03AtanDown ^ 2) = N3.frac (657667326586973992129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123035753005369288446132872022456737633790404016629874179920917417610200242323184000515912032920237811649 : Int) * (657667326586973992129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082F03AtanP5 * (q11EdgeS001G038082F03AtanDown ^ 2)) = N3.frac (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082F03AtanP5 * (q11EdgeS001G038082F03AtanDown ^ 2)) = q11EdgeS001G038082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082F03AtanDown ^ 2) 5 q11EdgeS001G038082F03AtanP5 q11EdgeS001G038082F03AtanP6 q11EdgeS001G038082F03AtanP5_exact hBridge19
def q11EdgeS001G038082F03AtanSeries : QI := ⟨((3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Rat) / (45045 * 2 ^ 520)), ((3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082F03AtanShifted : QI := ⟨((3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Rat) / (45045 * 2 ^ 520)), ((3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082F03AtanPositive : QI := ⟨((4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G038082F03AtanValue : QI := ⟨((13292722263 : Rat) / 8589934592), ((850734224833 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a3d5c6b075162f2d : q11EdgeS001G038082F03AtanSeries.lo = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a9941fe335e2303 : q11EdgeS001G038082F03AtanSeries.hi = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanSeries_exact : atser q11EdgeS001G038082F03AtanRatio = q11EdgeS001G038082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082F03AtanRatio q11EdgeS001G038082F03AtanDown q11EdgeS001G038082F03AtanUp q11EdgeS001G038082F03AtanH0 q11EdgeS001G038082F03AtanP6 q11EdgeS001G038082F03AtanSeries
    q11EdgeS001G038082F03AtanDown_exact q11EdgeS001G038082F03AtanUp_exact q11EdgeS001G038082F03AtanH0_exact q11EdgeS001G038082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F03AtanDown = N3.frac (25645025377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082F03AtanUp = N3.frac (12822512689) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082F03AtanH0 = N3.frac (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf02ff3d3be36a42
  have hBridge7 : q11EdgeS001G038082F03AtanP6 = N3.frac (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90cc546631e6e2de
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25645025377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25645025377 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25645025377 : Int) * (8945873848900985748119875274137357547159464250562482570262374666706773790853862986470583431069650147993932364511153307096453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (229417161874506443070849531443327366080626934971399152038498783875977130884245806786519119753776908299816201129910140760026011371687781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanH0) = N3.frac (229417161874506443070849531443327366080626934971399152038498783875977130884245806786519119753776908299816201129910140760026011371687781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25645025377 : Int) * (80916594753656470691050121794828061653296187681176135575318066401497686613820029132452804985334922454421869538713668310510721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2075108125877945254412237100207306428450501308781116782035824307712979244018207846012631478103746199187975970184095307759808155875566817 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanP6) = N3.frac (2075108125877945254412237100207306428450501308781116782035824307712979244018207846012631478103746199187975970184095307759808155875566817) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2075108125877945254412237100207306428450501308781116782035824307712979244018207846012631478103746199187975970184095307759808155875566817 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2075108125877945254412237100207306428450501308781116782035824307712979244018207846012631478103746199187975970184095307759808155875566817 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanP6) / (13 : Rat)) = N3.frac (2075108125877945254412237100207306428450501308781116782035824307712979244018207846012631478103746199187975970184095307759808155875566817) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((229417161874506443070849531443327366080626934971399152038498783875977130884245806786519119753776908299816201129910140760026011371687781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2075108125877945254412237100207306428450501308781116782035824307712979244018207846012631478103746199187975970184095307759808155875566817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanH0) - ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanP6) / (13 : Rat))) = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((229417161874506443070849531443327366080626934971399152038498783875977130884245806786519119753776908299816201129910140760026011371687781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2075108125877945254412237100207306428450501308781116782035824307712979244018207846012631478103746199187975970184095307759808155875566817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3605528295886396851102531678453421854027184339720386770345883142133045972790604236202221389005117944827518184295247125293274852164121683931930595828475336681833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanH0) + ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanP6) / (13 : Rat))) = N3.frac (3605528295886396851102531678453421854027184339720386770345883142133045972790604236202221389005117944827518184295247125293274852164121683931930595828475336681833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12822512689 : Int) * 1099511627776 - (25645025377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082F03AtanUp - q11EdgeS001G038082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3605528295886396851102531678453421854027184339720386770345883142133045972790604236202221389005117944827518184295247125293274852164121683931930595828475336681833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanH0) + ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F03AtanUp - q11EdgeS001G038082F03AtanDown)) = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082F03AtanSeries.lo = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d5c6b075162f2d
  have hBridge52 : q11EdgeS001G038082F03AtanSeries.hi = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a9941fe335e2303
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanH0) - ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanP6) / (13 : Rat))) = q11EdgeS001G038082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanH0) + ((q11EdgeS001G038082F03AtanDown * q11EdgeS001G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G038082F03AtanUp - q11EdgeS001G038082F03AtanDown)) = q11EdgeS001G038082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c047094f8fafc555 : q11EdgeS001G038082F03AtanShifted.lo = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_676af1fbfd782f5b : q11EdgeS001G038082F03AtanShifted.hi = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanShifted_exact : atanS q11EdgeS001G038082F03AtanReduced = q11EdgeS001G038082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082F03AtanReduced q11EdgeS001G038082F03AtanRatio q11EdgeS001G038082F03AtanIndex q11EdgeS001G038082F03AtanSeries q11EdgeS001G038082F03AtanShifted
    q11EdgeS001G038082F03AtanIndex_exact q11EdgeS001G038082F03AtanRatio_exact q11EdgeS001G038082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F03AtanSeries.lo = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3d5c6b075162f2d
  have hBridge5 : q11EdgeS001G038082F03AtanSeries.hi = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a9941fe335e2303
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082F03AtanSeries.lo) = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082F03AtanSeries.hi) = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082F03AtanShifted.lo = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c047094f8fafc555
  have hBridge17 : q11EdgeS001G038082F03AtanShifted.hi = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_676af1fbfd782f5b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082F03AtanSeries.lo) = q11EdgeS001G038082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082F03AtanSeries.hi) = q11EdgeS001G038082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_20b736eeef3487c4 : q11EdgeS001G038082F03AtanPositive.lo = N3.frac (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65c59eb02838e628 : q11EdgeS001G038082F03AtanPositive.hi = N3.frac (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082F03AtanPositive_exact : atanP q11EdgeS001G038082F03AtanMagnitude = q11EdgeS001G038082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082F03AtanMagnitude q11EdgeS001G038082F03AtanReduced q11EdgeS001G038082F03AtanShifted q11EdgeS001G038082F03AtanPositive
    q11EdgeS001G038082F03AtanReduced_exact q11EdgeS001G038082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F03AtanMagnitude = N3.frac (7398215930623865065941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (7398215930623865065941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7225659833448865065940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082F03AtanShifted.lo = N3.frac (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c047094f8fafc555
  have hBridge24 : q11EdgeS001G038082F03AtanShifted.hi = N3.frac (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_676af1fbfd782f5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3605528296027016014551515548516005901243217515962832373682226767623496698036929106177357731363437133240013180136141529405638613492447137996404136640097177659753 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F03AtanShifted.hi) = N3.frac (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3605528295886396851088151179141087693414107536615950136796721168063192833491095973749770442844071764454650648151988164132902178690745903449155125308257658640023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F03AtanShifted.lo) = N3.frac (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082F03AtanPositive.lo = N3.frac (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20b736eeef3487c4
  have hBridge46 : q11EdgeS001G038082F03AtanPositive.hi = N3.frac (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c59eb02838e628
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082F03AtanShifted.hi) = q11EdgeS001G038082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082F03AtanShifted.lo) = q11EdgeS001G038082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082F03AtanValue_exact : atanI q11EdgeS001G038082F03AtanArgument = q11EdgeS001G038082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082F03AtanArgument q11EdgeS001G038082F03AtanMagnitude q11EdgeS001G038082F03AtanPositive q11EdgeS001G038082F03AtanValue
    q11EdgeS001G038082F03AtanMagnitude_exact q11EdgeS001G038082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F03AtanArgument = N3.frac (7398215930623865065941) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (7398215930623865065941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7398215930623865065941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082F03AtanPositive.lo = N3.frac (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20b736eeef3487c4
  have hBridge10 : q11EdgeS001G038082F03AtanPositive.hi = N3.frac (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65c59eb02838e628
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701468449664 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78092117824262644901210116913715352915126577506571164757300553349509891950643033555541938304575102358524885535059995482134542092699315036145920211270907840112748749737951232 rfl
  have hInt13 : (4563504601032160268285404967704961292695792234555282704352477372018950755169426881688687480369379685620974029824049120594737367340213647436897054890105900936932285917864749307 : Int) * 1099511627776 < ((1701468449664 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2870905480829371565793672480958268723316846241773625904088196640168297045230328272938796087871831952818708928195458872490069284329488835565597750293997930559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G038082F03AtanPositive.lo) = N3.frac (1701468449664) 1099511627776 := root129_rdn_cert (1701468449664 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701468449666 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78092134338129323855674697990124357053085753338333022715493840273816189601485005698618820399469110381584147514493718241460087668828058117880617977961244345878453218101428223 rfl
  have hInt17 : (4563504601034842365991940810521817228638585304072102384195717344749543327285539917820071743794438697289274930846352538112306283959863045719385961964184605953470400327519999749 : Int) * 1099511627776 ≤ (1701468449666 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2870905464315504886839207899881859719178887065941864046130003353243990747579486300795719205776937944795649666216025149730743738753360092483863052527307594054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G038082F03AtanPositive.hi) = N3.frac (1701468449666) 1099511627776 := root129_rup_cert (1701468449666 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082F03AtanValue.lo = N3.frac (13292722263) (8589934592) := rfl
  have hBridge20 : q11EdgeS001G038082F03AtanValue.hi = N3.frac (850734224833) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701468449664 : Int) * 8589934592 = (13292722263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082F03AtanPositive.lo) = q11EdgeS001G038082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701468449666 : Int) * 549755813888 = (850734224833 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082F03AtanPositive.hi) = q11EdgeS001G038082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082F03 : EV := ⟨⟨((657178152803 : Rat) / 137438953472), ((5257425222431 : Rat) / 1099511627776)⟩, ⟨((3902694477105 : Rat) / 2199023255552), ((3902694477107 : Rat) / 2199023255552)⟩, ⟨((13292722263 : Rat) / 8589934592), ((850734224833 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G038082F03AtU_exact : edge q11EdgeS001G038082F03U q11EdgeS001G038082Y = q11EdgeS001G038082F03 := by
  refine q11Edge082_exact q11EdgeS001G038082F03U q11EdgeS001G038082Y q11EdgeS001G038082F03LogArgument q11EdgeS001G038082F03AtanArgument q11EdgeS001G038082F03LogValue q11EdgeS001G038082F03AtanValue q11EdgeS001G038082F03
    q11EdgeS001G038082F03LogArgument_exact q11EdgeS001G038082F03AtanArgument_exact q11EdgeS001G038082F03LogValue_exact q11EdgeS001G038082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082F03U = N3.frac (7398215930623865065941) (1254542340027424045000) := rfl
  have hBridge5 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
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
  have hInt17 : 0 < (1254542340027424045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254542340027424044999 rfl
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (7398215930623865065941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7398215930623865065941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082F03LogValue.lo = N3.frac (3902694477105) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082F03LogValue.hi = N3.frac (3902694477107) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902694477105 : Int) * (2199023255552 : Int) = (3902694477105 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.lo) = N3.frac (3902694477105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902694477107 : Int) * (2199023255552 : Int) = (3902694477107 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.hi) = N3.frac (3902694477107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082F03AtanValue.lo = N3.frac (13292722263) (8589934592) := rfl
  have hBridge37 : q11EdgeS001G038082F03AtanValue.hi = N3.frac (850734224833) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902694477105 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703671221553 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703671221553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7398215930623865065941 : Int) * (1703671221553 : Int) * (2758767780794930184396304547840000 : Int) = (12604127571838824898265946365426373 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.lo) - (1 : Rat))) = N3.frac (12604127571838824898265946365426373) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (33676364511656862602493952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (13292722263 : Int) * (33676364511656862602493952 : Int) = (7167938357920355959453125 : Int) * 250908468005484809 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.lo) = N3.frac (7167938357920355959453125) (33676364511656862602493952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (33676364511656862602493952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12604127571838824898265946365426373 : Int) * 33676364511656862602493952 + (7167938357920355959453125 : Int) * 2758767780794930184396304547840000) * (2758767780794930184396304547840000 : Int) = (13191325082119660458464346365426373 : Int) * 2758767780794930184396304547840000 * 33676364511656862602493952 := rfl
  have hBridge57 : ((q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.lo)) = N3.frac (13191325082119660458464346365426373) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902694477107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703671221555 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703671221555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7398215930623865065941 : Int) * (1703671221555 : Int) * (551753556158986036879260909568000 : Int) = (2520825514370724266025438819111651 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.hi) - (1 : Rat))) = N3.frac (2520825514370724266025438819111651) (551753556158986036879260909568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (850734224833 : Int) * (2155287328746039206559612928 : Int) = (458748054907442019208671875 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.hi) = N3.frac (458748054907442019208671875) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2520825514370724266025438819111651 : Int) * 2155287328746039206559612928 + (458748054907442019208671875 : Int) * 551753556158986036879260909568000) * (551753556158986036879260909568000 : Int) = (2638265016427029422942858819111651 : Int) * 551753556158986036879260909568000 * 2155287328746039206559612928 := rfl
  have hBridge77 : ((q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.hi)) = N3.frac (2638265016427029422942858819111651) (551753556158986036879260909568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2758767780794930184396304547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5257425222424 : Int) * 2758767780794930184396304547840000 ≤ (13191325082119660458464346365426373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1814042867263137918465956745576448 rfl
  have hInt80 : (13191325082119660458464346365426373 : Int) * 1099511627776 < ((5257425222424 : Int)+1) * 2758767780794930184396304547840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944724913531792265930347802263551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.lo))) = N3.frac (5257425222424) 1099511627776 := root129_rdn_cert (5257425222424 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (551753556158986036879260909568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5257425222431 : Int)-1) * 551753556158986036879260909568000 < (2638265016427029422942858819111651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457838960936189896862014086578175 rfl
  have hInt84 : (2638265016427029422942858819111651 : Int) * 1099511627776 ≤ (5257425222431 : Int) * 551753556158986036879260909568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93914595222796140017246822989824 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.hi))) = N3.frac (5257425222431) 1099511627776 := root129_rup_cert (5257425222431 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082F03.g.lo = N3.frac (657178152803) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5257425222424 : Int) * 137438953472 = (657178152803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.lo))) = q11EdgeS001G038082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082F03.g.hi = N3.frac (5257425222431) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5257425222431 : Int) * 1099511627776 = (5257425222431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082F03AtanValue.hi))) = q11EdgeS001G038082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082F03.l.lo = N3.frac (3902694477105) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902694477105 : Int) * 2199023255552 = (3902694477105 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.lo) = q11EdgeS001G038082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082F03.l.hi = N3.frac (3902694477107) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902694477107 : Int) * 2199023255552 = (3902694477107 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082F03LogValue.hi) = q11EdgeS001G038082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082F03.a.lo = N3.frac (13292722263) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13292722263 : Int) * 8589934592 = (13292722263 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS001G038082F03AtanValue.lo = q11EdgeS001G038082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082F03.a.hi = N3.frac (850734224833) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850734224833 : Int) * 549755813888 = (850734224833 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G038082F03AtanValue.hi = q11EdgeS001G038082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082F03_exact : edge (q11EdgeS001G038082X + frequencyEdge 3) q11EdgeS001G038082Y = q11EdgeS001G038082F03 := by
  rw [q11EdgeS001G038082F03U_exact]
  exact q11EdgeS001G038082F03AtU_exact

end Li2Lean.P0.Q11Data
end
