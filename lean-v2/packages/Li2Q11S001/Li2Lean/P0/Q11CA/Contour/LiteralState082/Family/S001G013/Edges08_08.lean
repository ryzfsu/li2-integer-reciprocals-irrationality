/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082P08U : Rat := ((90159352424743440359 : Rat) / 78256693740363205000)
def q11EdgeS001G013082P08LogArgument : Rat := ((8182663137761488014419727363999390048881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082P08AtanArgument : Rat := ((90159352424743440359 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082P08U_exact : q11EdgeS001G013082X - pinnedEdge 8 = q11EdgeS001G013082P08U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (40 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (90159352424743440359 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 8) = N3.frac (90159352424743440359) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P08U = N3.frac (90159352424743440359) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90159352424743440359 : Int) * 78256693740363205000 = (90159352424743440359 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 8) = q11EdgeS001G013082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P08LogArgument_exact : q11EdgeS001G013082P08U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P08LogArgument := by
  have hBridge1 : q11EdgeS001G013082P08U = N3.frac (90159352424743440359) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90159352424743440359 : Int) * (90159352424743440359 : Int) * (6124110115173001632499805317872025000000 : Int) = (8128708829649090878443164863999390048881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082P08U * q11EdgeS001G013082P08U) = N3.frac (8128708829649090878443164863999390048881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08U ^ 2) = (q11EdgeS001G013082P08U * q11EdgeS001G013082P08U) := pow_two q11EdgeS001G013082P08U
  have hBridge8 : (q11EdgeS001G013082P08U ^ 2) = N3.frac (8128708829649090878443164863999390048881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((8128708829649090878443164863999390048881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (8182663137761488014419727363999390048881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P08U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (8182663137761488014419727363999390048881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P08LogArgument = N3.frac (8182663137761488014419727363999390048881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8182663137761488014419727363999390048881 : Int) * 6124110115173001632499805317872025000000 = (8182663137761488014419727363999390048881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082P08U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P08AtanArgument_exact : q11EdgeS001G013082P08U / q11EdgeS001G013082Y = q11EdgeS001G013082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P08U = N3.frac (90159352424743440359) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90159352424743440359 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (90159352424743440359 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P08U / q11EdgeS001G013082Y) = N3.frac (90159352424743440359) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P08AtanArgument = N3.frac (90159352424743440359) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (90159352424743440359 : Int) * 7345359631250000000 = (90159352424743440359 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082P08U / q11EdgeS001G013082Y) = q11EdgeS001G013082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P08LogK : Int := 1
def q11EdgeS001G013082P08LogDown : Rat := ((367275126383 : Rat) / 549755813888)
def q11EdgeS001G013082P08LogUp : Rat := ((734550252767 : Rat) / 1099511627776)
def q11EdgeS001G013082P08LogY : Rat := ((-182480687505 : Rat) / 917030940271)
theorem q11EdgeS001G013082P08LogK_exact : logRed q11EdgeS001G013082P08LogArgument = q11EdgeS001G013082P08LogK := by
  have hBridge1 : q11EdgeS001G013082P08LogArgument = N3.frac (8182663137761488014419727363999390048881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-563329943973635257722405809999689306479 : Int) * 8182663137761488014419727363999390048881 + (752687179077623984396005935446595643072 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P08LogArgument.num = (8182663137761488014419727363999390048881 : Int) ∧ q11EdgeS001G013082P08LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-563329943973635257722405809999689306479) (752687179077623984396005935446595643072) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8182663137761488014419727363999390048881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8182663137761488014419727363999390048881 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8182663137761488014419727363999390048881 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8182663137761488014419727363999390048881 : Int) * 1 * (6124110115173001632499805317872025000000 : Int) = (8182663137761488014419727363999390048881 : Int) * 6124110115173001632499805317872025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P08LogArgument / pow2z (0 : Int)) = N3.frac (8182663137761488014419727363999390048881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt41 : (4 : Int) * 6124110115173001632499805317872025000000 < (8182663137761488014419727363999390048881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51548952592457513259960820510070146642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8182663137761488014419727363999390048881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G013082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G013082P08LogDown_exact : rdn (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK) = q11EdgeS001G013082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogArgument = N3.frac (8182663137761488014419727363999390048881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12248220230346003264999610635744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8182663137761488014419727363999390048881 : Int) * 1 * (12248220230346003264999610635744050000000 : Int) = (8182663137761488014419727363999390048881 : Int) * 6124110115173001632499805317872025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK) = N3.frac (8182663137761488014419727363999390048881) (12248220230346003264999610635744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12248220230346003264999610635744050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734550252766 : Int) * 12248220230346003264999610635744050000000 ≤ (8182663137761488014419727363999390048881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8513977635223320699725132135742217318656 rfl
  have hInt18 : (8182663137761488014419727363999390048881 : Int) * 1099511627776 < ((734550252766 : Int)+1) * 12248220230346003264999610635744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3734242595122682565274478500001832681343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK)) = N3.frac (734550252766) 1099511627776 := root129_rdn_cert (734550252766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P08LogDown = N3.frac (367275126383) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734550252766 : Int) * 549755813888 = (367275126383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK)) = q11EdgeS001G013082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P08LogUp_exact : rup (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK) = q11EdgeS001G013082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogArgument = N3.frac (8182663137761488014419727363999390048881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12248220230346003264999610635744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8182663137761488014419727363999390048881 : Int) * 1 * (12248220230346003264999610635744050000000 : Int) = (8182663137761488014419727363999390048881 : Int) * 6124110115173001632499805317872025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK) = N3.frac (8182663137761488014419727363999390048881) (12248220230346003264999610635744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12248220230346003264999610635744050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734550252767 : Int)-1) * 12248220230346003264999610635744050000000 < (8182663137761488014419727363999390048881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8513977635223320699725132135742217318655 rfl
  have hInt18 : (8182663137761488014419727363999390048881 : Int) * 1099511627776 ≤ (734550252767 : Int) * 12248220230346003264999610635744050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3734242595122682565274478500001832681344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK)) = N3.frac (734550252767) 1099511627776 := root129_rup_cert (734550252767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P08LogUp = N3.frac (734550252767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734550252767 : Int) * 1099511627776 = (734550252767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P08LogArgument / pow2z q11EdgeS001G013082P08LogK)) = q11EdgeS001G013082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P08LogY_exact : logCoordinate q11EdgeS001G013082P08LogDown = q11EdgeS001G013082P08LogY := by
  have hBridge1 : q11EdgeS001G013082P08LogDown = N3.frac (367275126383) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367275126383 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182480687505 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P08LogDown - (1 : Rat)) = N3.frac (-182480687505) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367275126383 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917030940271 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P08LogDown + (1 : Rat)) = N3.frac (917030940271) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182480687505 : Int) * 549755813888 * (917030940271 : Int) = (-182480687505 : Int) * 549755813888 * (917030940271 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P08LogDown - (1 : Rat)) / (q11EdgeS001G013082P08LogDown + (1 : Rat))) = N3.frac (-182480687505) (917030940271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P08LogDown = ((q11EdgeS001G013082P08LogDown - (1 : Rat)) / (q11EdgeS001G013082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P08LogDown = N3.frac (-182480687505) (917030940271) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt23 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182480687505 : Int) * 917030940271 = (-182480687505 : Int) * 917030940271 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P08LogDown = q11EdgeS001G013082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P08LogH0 : Rat := ((32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452 : Rat) / 32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477)
def q11EdgeS001G013082P08LogH1 : Rat := ((39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677 : Rat) / 115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391)
def q11EdgeS001G013082P08LogH2 : Rat := ((47128900407800906219106004373348365383400452816116695135321759558015748192 : Rat) / 228962660354731146907580105619316949506686097336887988777428872308941871585)
def q11EdgeS001G013082P08LogH3 : Rat := ((8026428768194829216984279561872056795110256543991 : Rat) / 54453610498243636488139401450037756459419130417037)
def q11EdgeS001G013082P08LogH4 : Rat := ((9550096011368135233213076 : Rat) / 83253628796017122585790659)
def q11EdgeS001G013082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P08LogP1 : Rat := ((33299201312297463125025 : Rat) / 840945745414314369553441)
def q11EdgeS001G013082P08LogP2 : Rat := ((1108836808036913090310296684376349638781250625 : Rat) / 707189746730436837508303914935555278693754940481)
def q11EdgeS001G013082P08LogP3 : Rat := ((36923380093306506583352012042892222692144831949754720743290234390625 : Rat) / 594708208713587394565143131478745323393989863212696074746568499503745121)
def q11EdgeS001G013082P08LogP4 : Rat := ((1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625 : Rat) / 500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361)
def q11EdgeS001G013082P08LogP5 : Rat := ((40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625 : Rat) / 420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201)
def q11EdgeS001G013082P08LogP6 : Rat := ((1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625 : Rat) / 353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641)
theorem q11EdgeS001G013082P08LogH6_exact : hsum (q11EdgeS001G013082P08LogY ^ 2) 6 0 = q11EdgeS001G013082P08LogH6 := by
  have hBridge1 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt2 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge6 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge8 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P08LogH5_exact : hsum (q11EdgeS001G013082P08LogY ^ 2) 5 1 = q11EdgeS001G013082P08LogH5 := by
  have hBridge1 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt2 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge6 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge8 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33299201312297463125025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840945745414314369553441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH6)) = q11EdgeS001G013082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 5 0 q11EdgeS001G013082P08LogH6 q11EdgeS001G013082P08LogH5 q11EdgeS001G013082P08LogH6_exact hBridge32
theorem q11EdgeS001G013082P08LogH4_exact : hsum (q11EdgeS001G013082P08LogY ^ 2) 4 2 = q11EdgeS001G013082P08LogH4 := by
  have hBridge1 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt2 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge6 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge8 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogH4 = N3.frac (9550096011368135233213076) (83253628796017122585790659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9250403199557458065087851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33299201312297463125025 : Int) * (1 : Int) * (9250403199557458065087851 : Int) = (33299201312297463125025 : Int) * 840945745414314369553441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH5) = N3.frac (33299201312297463125025) (9250403199557458065087851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9250403199557458065087851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83253628796017122585790659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9250403199557458065087851 + (33299201312297463125025 : Int) * 9) * (83253628796017122585790659 : Int) = (9550096011368135233213076 : Int) * 9 * 9250403199557458065087851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH5)) = N3.frac (9550096011368135233213076) (83253628796017122585790659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83253628796017122585790659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83253628796017122585790659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9550096011368135233213076 : Int) * 83253628796017122585790659 = (9550096011368135233213076 : Int) * 83253628796017122585790659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH5)) = q11EdgeS001G013082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 4 1 q11EdgeS001G013082P08LogH5 q11EdgeS001G013082P08LogH4 q11EdgeS001G013082P08LogH5_exact hBridge32
theorem q11EdgeS001G013082P08LogH3_exact : hsum (q11EdgeS001G013082P08LogY ^ 2) 3 3 = q11EdgeS001G013082P08LogH3 := by
  have hBridge1 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt2 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge6 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge8 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogH3 = N3.frac (8026428768194829216984279561872056795110256543991) (54453610498243636488139401450037756459419130417037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P08LogH4 = N3.frac (9550096011368135233213076) (83253628796017122585790659) := rfl
  have hInt19 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83253628796017122585790659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7779087214034805212591343064291108065631304345291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33299201312297463125025 : Int) * (9550096011368135233213076 : Int) * (7779087214034805212591343064291108065631304345291 : Int) = (35334507737146286341848071082992675639850314100 : Int) * 840945745414314369553441 * 83253628796017122585790659 := rfl
  have hBridge23 : ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH4) = N3.frac (35334507737146286341848071082992675639850314100) (7779087214034805212591343064291108065631304345291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7779087214034805212591343064291108065631304345291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54453610498243636488139401450037756459419130417037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7779087214034805212591343064291108065631304345291 + (35334507737146286341848071082992675639850314100 : Int) * 7) * (54453610498243636488139401450037756459419130417037 : Int) = (8026428768194829216984279561872056795110256543991 : Int) * 7 * 7779087214034805212591343064291108065631304345291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH4)) = N3.frac (8026428768194829216984279561872056795110256543991) (54453610498243636488139401450037756459419130417037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54453610498243636488139401450037756459419130417037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54453610498243636488139401450037756459419130417037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8026428768194829216984279561872056795110256543991 : Int) * 54453610498243636488139401450037756459419130417037 = (8026428768194829216984279561872056795110256543991 : Int) * 54453610498243636488139401450037756459419130417037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH4)) = q11EdgeS001G013082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 3 2 q11EdgeS001G013082P08LogH4 q11EdgeS001G013082P08LogH3 q11EdgeS001G013082P08LogH4_exact hBridge32
theorem q11EdgeS001G013082P08LogH2_exact : hsum (q11EdgeS001G013082P08LogY ^ 2) 2 4 = q11EdgeS001G013082P08LogH2 := by
  have hBridge1 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt2 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge6 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge8 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogH2 = N3.frac (47128900407800906219106004373348365383400452816116695135321759558015748192) (228962660354731146907580105619316949506686097336887988777428872308941871585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P08LogH3 = N3.frac (8026428768194829216984279561872056795110256543991) (54453610498243636488139401450037756459419130417037) := rfl
  have hInt19 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54453610498243636488139401450037756459419130417037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45792532070946229381516021123863389901337219467377597755485774461788374317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33299201312297463125025 : Int) * (8026428768194829216984279561872056795110256543991 : Int) * (45792532070946229381516021123863389901337219467377597755485774461788374317 : Int) = (267273667370935367517996649896995096412646669747819475967197019245474775 : Int) * 840945745414314369553441 * 54453610498243636488139401450037756459419130417037 := rfl
  have hBridge23 : ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH3) = N3.frac (267273667370935367517996649896995096412646669747819475967197019245474775) (45792532070946229381516021123863389901337219467377597755485774461788374317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45792532070946229381516021123863389901337219467377597755485774461788374317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228962660354731146907580105619316949506686097336887988777428872308941871585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45792532070946229381516021123863389901337219467377597755485774461788374317 + (267273667370935367517996649896995096412646669747819475967197019245474775 : Int) * 5) * (228962660354731146907580105619316949506686097336887988777428872308941871585 : Int) = (47128900407800906219106004373348365383400452816116695135321759558015748192 : Int) * 5 * 45792532070946229381516021123863389901337219467377597755485774461788374317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH3)) = N3.frac (47128900407800906219106004373348365383400452816116695135321759558015748192) (228962660354731146907580105619316949506686097336887988777428872308941871585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228962660354731146907580105619316949506686097336887988777428872308941871585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228962660354731146907580105619316949506686097336887988777428872308941871585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47128900407800906219106004373348365383400452816116695135321759558015748192 : Int) * 228962660354731146907580105619316949506686097336887988777428872308941871585 = (47128900407800906219106004373348365383400452816116695135321759558015748192 : Int) * 228962660354731146907580105619316949506686097336887988777428872308941871585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH3)) = q11EdgeS001G013082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 2 3 q11EdgeS001G013082P08LogH3 q11EdgeS001G013082P08LogH2 q11EdgeS001G013082P08LogH3_exact hBridge32
theorem q11EdgeS001G013082P08LogH1_exact : hsum (q11EdgeS001G013082P08LogY ^ 2) 1 5 = q11EdgeS001G013082P08LogH1 := by
  have hBridge1 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt2 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge6 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge8 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogH1 = N3.frac (39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677) (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P08LogH2 = N3.frac (47128900407800906219106004373348365383400452816116695135321759558015748192) (228962660354731146907580105619316949506686097336887988777428872308941871585) := rfl
  have hInt19 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228962660354731146907580105619316949506686097336887988777428872308941871585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38509035016810773777409694614451658389265243997207937851024350019715428486354398585590280643374797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33299201312297463125025 : Int) * (47128900407800906219106004373348365383400452816116695135321759558015748192 : Int) * (38509035016810773777409694614451658389265243997207937851024350019715428486354398585590280643374797 : Int) = (313870948461316076280068014949608371166124252605149796070178497447290913633743411029871162740960 : Int) * 840945745414314369553441 * 228962660354731146907580105619316949506686097336887988777428872308941871585 := rfl
  have hBridge23 : ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH2) = N3.frac (313870948461316076280068014949608371166124252605149796070178497447290913633743411029871162740960) (38509035016810773777409694614451658389265243997207937851024350019715428486354398585590280643374797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38509035016810773777409694614451658389265243997207937851024350019715428486354398585590280643374797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38509035016810773777409694614451658389265243997207937851024350019715428486354398585590280643374797 + (313870948461316076280068014949608371166124252605149796070178497447290913633743411029871162740960 : Int) * 3) * (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 : Int) = (39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677 : Int) * 3 * 38509035016810773777409694614451658389265243997207937851024350019715428486354398585590280643374797 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH2)) = N3.frac (39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677) (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677 : Int) * 115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 = (39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677 : Int) * 115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH2)) = q11EdgeS001G013082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 1 4 q11EdgeS001G013082P08LogH2 q11EdgeS001G013082P08LogH1 q11EdgeS001G013082P08LogH2_exact hBridge32
theorem q11EdgeS001G013082P08LogH0_exact : hsum (q11EdgeS001G013082P08LogY ^ 2) 0 6 = q11EdgeS001G013082P08LogH0 := by
  have hBridge1 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt2 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge6 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge8 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P08LogH0 = N3.frac (32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452) (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P08LogH1 = N3.frac (39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677) (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391) := rfl
  have hInt19 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33299201312297463125025 : Int) * (39450647862194722006249898659300483502763616755023387239234885512057301227255628818679894131597677 : Int) * (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) = (437891688354593198409113725066228644564581887425988494203745021384803931060074835819432589275948145672691142532150188975 : Int) * 840945745414314369553441 * 115527105050432321332229083843354975167795731991623813553073050059146285459063195756770841930124391 := rfl
  have hBridge23 : ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH1) = N3.frac (437891688354593198409113725066228644564581887425988494203745021384803931060074835819432589275948145672691142532150188975) (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 + (437891688354593198409113725066228644564581887425988494203745021384803931060074835819432589275948145672691142532150188975 : Int) * 1) * (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) = (32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452 : Int) * 1 * 32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH1)) = N3.frac (32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452) (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452 : Int) * 32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 = (32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452 : Int) * 32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P08LogY ^ 2) * q11EdgeS001G013082P08LogH1)) = q11EdgeS001G013082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 0 5 q11EdgeS001G013082P08LogH1 q11EdgeS001G013082P08LogH0 q11EdgeS001G013082P08LogH1_exact hBridge32
theorem q11EdgeS001G013082P08LogP0_exact : (q11EdgeS001G013082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P08LogP0 := by
  have hBridge1 : q11EdgeS001G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P08LogP1_exact : (q11EdgeS001G013082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P08LogP1 := by
  have hBridge1 : q11EdgeS001G013082P08LogP1 = N3.frac (33299201312297463125025) (840945745414314369553441) := rfl
  have hBridge2 : q11EdgeS001G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt4 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge8 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge10 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33299201312297463125025 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 1 * 840945745414314369553441 := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogP0 * (q11EdgeS001G013082P08LogY ^ 2)) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33299201312297463125025 : Int) * 840945745414314369553441 = (33299201312297463125025 : Int) * 840945745414314369553441 := rfl
  have hBridge19 : (q11EdgeS001G013082P08LogP0 * (q11EdgeS001G013082P08LogY ^ 2)) = q11EdgeS001G013082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 0 q11EdgeS001G013082P08LogP0 q11EdgeS001G013082P08LogP1 q11EdgeS001G013082P08LogP0_exact hBridge19
theorem q11EdgeS001G013082P08LogP2_exact : (q11EdgeS001G013082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P08LogP2 := by
  have hBridge1 : q11EdgeS001G013082P08LogP2 = N3.frac (1108836808036913090310296684376349638781250625) (707189746730436837508303914935555278693754940481) := rfl
  have hBridge2 : q11EdgeS001G013082P08LogP1 = N3.frac (33299201312297463125025) (840945745414314369553441) := rfl
  have hBridge3 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt4 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge8 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge10 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge9.trans hBridge8
  have hInt11 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707189746730436837508303914935555278693754940481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33299201312297463125025 : Int) * (33299201312297463125025 : Int) * (707189746730436837508303914935555278693754940481 : Int) = (1108836808036913090310296684376349638781250625 : Int) * 840945745414314369553441 * 840945745414314369553441 := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogP1 * (q11EdgeS001G013082P08LogY ^ 2)) = N3.frac (1108836808036913090310296684376349638781250625) (707189746730436837508303914935555278693754940481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707189746730436837508303914935555278693754940481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707189746730436837508303914935555278693754940481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1108836808036913090310296684376349638781250625 : Int) * 707189746730436837508303914935555278693754940481 = (1108836808036913090310296684376349638781250625 : Int) * 707189746730436837508303914935555278693754940481 := rfl
  have hBridge19 : (q11EdgeS001G013082P08LogP1 * (q11EdgeS001G013082P08LogY ^ 2)) = q11EdgeS001G013082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 1 q11EdgeS001G013082P08LogP1 q11EdgeS001G013082P08LogP2 q11EdgeS001G013082P08LogP1_exact hBridge19
theorem q11EdgeS001G013082P08LogP3_exact : (q11EdgeS001G013082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P08LogP3 := by
  have hBridge1 : q11EdgeS001G013082P08LogP3 = N3.frac (36923380093306506583352012042892222692144831949754720743290234390625) (594708208713587394565143131478745323393989863212696074746568499503745121) := rfl
  have hBridge2 : q11EdgeS001G013082P08LogP2 = N3.frac (1108836808036913090310296684376349638781250625) (707189746730436837508303914935555278693754940481) := rfl
  have hBridge3 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt4 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge8 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge10 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge9.trans hBridge8
  have hInt11 : (707189746730436837508303914935555278693754940481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594708208713587394565143131478745323393989863212696074746568499503745121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1108836808036913090310296684376349638781250625 : Int) * (33299201312297463125025 : Int) * (594708208713587394565143131478745323393989863212696074746568499503745121 : Int) = (36923380093306506583352012042892222692144831949754720743290234390625 : Int) * 707189746730436837508303914935555278693754940481 * 840945745414314369553441 := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogP2 * (q11EdgeS001G013082P08LogY ^ 2)) = N3.frac (36923380093306506583352012042892222692144831949754720743290234390625) (594708208713587394565143131478745323393989863212696074746568499503745121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594708208713587394565143131478745323393989863212696074746568499503745121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594708208713587394565143131478745323393989863212696074746568499503745121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36923380093306506583352012042892222692144831949754720743290234390625 : Int) * 594708208713587394565143131478745323393989863212696074746568499503745121 = (36923380093306506583352012042892222692144831949754720743290234390625 : Int) * 594708208713587394565143131478745323393989863212696074746568499503745121 := rfl
  have hBridge19 : (q11EdgeS001G013082P08LogP2 * (q11EdgeS001G013082P08LogY ^ 2)) = q11EdgeS001G013082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 2 q11EdgeS001G013082P08LogP2 q11EdgeS001G013082P08LogP3 q11EdgeS001G013082P08LogP2_exact hBridge19
theorem q11EdgeS001G013082P08LogP4_exact : (q11EdgeS001G013082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P08LogP4 := by
  have hBridge1 : q11EdgeS001G013082P08LogP4 = N3.frac (1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625) (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361) := rfl
  have hBridge2 : q11EdgeS001G013082P08LogP3 = N3.frac (36923380093306506583352012042892222692144831949754720743290234390625) (594708208713587394565143131478745323393989863212696074746568499503745121) := rfl
  have hBridge3 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt4 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge8 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge10 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge9.trans hBridge8
  have hInt11 : (594708208713587394565143131478745323393989863212696074746568499503745121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36923380093306506583352012042892222692144831949754720743290234390625 : Int) * (33299201312297463125025 : Int) * (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 : Int) = (1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625 : Int) * 594708208713587394565143131478745323393989863212696074746568499503745121 * 840945745414314369553441 := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogP3 * (q11EdgeS001G013082P08LogY ^ 2)) = N3.frac (1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625) (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625 : Int) * 500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 = (1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625 : Int) * 500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 := rfl
  have hBridge19 : (q11EdgeS001G013082P08LogP3 * (q11EdgeS001G013082P08LogY ^ 2)) = q11EdgeS001G013082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 3 q11EdgeS001G013082P08LogP3 q11EdgeS001G013082P08LogP4 q11EdgeS001G013082P08LogP3_exact hBridge19
theorem q11EdgeS001G013082P08LogP5_exact : (q11EdgeS001G013082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P08LogP5 := by
  have hBridge1 : q11EdgeS001G013082P08LogP5 = N3.frac (40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625) (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201) := rfl
  have hBridge2 : q11EdgeS001G013082P08LogP4 = N3.frac (1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625) (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361) := rfl
  have hBridge3 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt4 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge8 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge10 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge9.trans hBridge8
  have hInt11 : (500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1229519066857490050467532786309966127286765515056565535284841291231632824422400039062890625 : Int) * (33299201312297463125025 : Int) * (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 : Int) = (40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625 : Int) * 500117337880659399706619410577294264795652519444258933130186363892408162160446734877795852511361 * 840945745414314369553441 := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogP4 * (q11EdgeS001G013082P08LogY ^ 2)) = N3.frac (40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625) (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625 : Int) * 420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 = (40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625 : Int) * 420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 := rfl
  have hBridge19 : (q11EdgeS001G013082P08LogP4 * (q11EdgeS001G013082P08LogY ^ 2)) = q11EdgeS001G013082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 4 q11EdgeS001G013082P08LogP4 q11EdgeS001G013082P08LogP5 q11EdgeS001G013082P08LogP4_exact hBridge19
theorem q11EdgeS001G013082P08LogP6_exact : (q11EdgeS001G013082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P08LogP6 := by
  have hBridge1 : q11EdgeS001G013082P08LogP6 = N3.frac (1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625) (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641) := rfl
  have hBridge2 : q11EdgeS001G013082P08LogP5 = N3.frac (40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625) (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201) := rfl
  have hBridge3 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hInt4 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge8 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge10 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge9.trans hBridge8
  have hInt11 : (420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40942002924595684989460664868035756969340429301732561021204099092461702636909566654037913006742829517822275390625 : Int) * (33299201312297463125025 : Int) * (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 : Int) = (1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625 : Int) * 420571547498673639524306477746760430642322032980617317233648850338538748191088632009558948541320679250508812455949143201 * 840945745414314369553441 := rfl
  have hBridge15 : (q11EdgeS001G013082P08LogP5 * (q11EdgeS001G013082P08LogY ^ 2)) = N3.frac (1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625) (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625 : Int) * 353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 = (1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625 : Int) * 353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 := rfl
  have hBridge19 : (q11EdgeS001G013082P08LogP5 * (q11EdgeS001G013082P08LogY ^ 2)) = q11EdgeS001G013082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08LogY ^ 2) 5 q11EdgeS001G013082P08LogP5 q11EdgeS001G013082P08LogP6 q11EdgeS001G013082P08LogP5_exact hBridge19
def q11EdgeS001G013082P08LogPositive : QI := ⟨((318621102459 : Rat) / 1099511627776), ((159310552987 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082P08LogPositive_exact : logPos q11EdgeS001G013082P08LogArgument q11EdgeS001G013082P08LogK = q11EdgeS001G013082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P08LogArgument q11EdgeS001G013082P08LogK q11EdgeS001G013082P08LogDown q11EdgeS001G013082P08LogUp q11EdgeS001G013082P08LogY q11EdgeS001G013082P08LogH0 q11EdgeS001G013082P08LogP6 q11EdgeS001G013082P08LogPositive
    q11EdgeS001G013082P08LogDown_exact q11EdgeS001G013082P08LogUp_exact q11EdgeS001G013082P08LogY_exact q11EdgeS001G013082P08LogH0_exact q11EdgeS001G013082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P08LogDown = N3.frac (367275126383) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082P08LogUp = N3.frac (734550252767) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P08LogY = N3.frac (-182480687505) (917030940271) := rfl
  have hBridge7 : q11EdgeS001G013082P08LogH0 = N3.frac (32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452) (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477) := rfl
  have hBridge8 : q11EdgeS001G013082P08LogP6 = N3.frac (1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625) (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367275126383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367275126382 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917030940271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917030940270 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182480687505 : Int) * 1 < (0 : Int) * 917030940271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182480687504 rfl
  have hBridge16 : q11EdgeS001G013082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082P08LogY) = N3.frac (182480687505) (917030940271) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182480687505) (917030940271))
  have hInt18 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182480687505 : Int) * (32821900845752463441780712511566781804023378426933521921194706497452287541773899500555471626957640447961869701640234215452 : Int) * (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 : Int) = (-5989363031553850487903522960559461608318510270439614489110598472621783961557847588126138591876751120456678159180539165804905254327260 : Int) * 917030940271 * 32384009157397870243371598786500553159458796539507533426990961476067483610713824664736039037681692302289178559108084026477 := rfl
  have hBridge22 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0) = N3.frac (-5989363031553850487903522960559461608318510270439614489110598472621783961557847588126138591876751120456678159180539165804905254327260) (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5989363031553850487903522960559461608318510270439614489110598472621783961557847588126138591876751120456678159180539165804905254327260 : Int) * (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 : Int) = (-11978726063107700975807045921118923216637020540879228978221196945243567923115695176252277183753502240913356318361078331609810508654520 : Int) * 1 * 29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) = N3.frac (-11978726063107700975807045921118923216637020540879228978221196945243567923115695176252277183753502240913356318361078331609810508654520) (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324333534558518286970378558992139166117442764171823838341693323634800268589554563264920511319934432331910256152765436713951587918802380066114170598976097711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182480687505 : Int) * (1363335997514783206805320199637684038897334112680437567043568042567642614361116326037998125497101344164274656035207540470251465087890625 : Int) * (324333534558518286970378558992139166117442764171823838341693323634800268589554563264920511319934432331910256152765436713951587918802380066114170598976097711 : Int) = (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625 : Int) * 917030940271 * 353677853511323825855657391652735307905261621521186557685231172791293847471617403225361398434235483217428236609816441517983386980845904931304641 := rfl
  have hBridge32 : ((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) = N3.frac (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625) (324333534558518286970378558992139166117442764171823838341693323634800268589554563264920511319934432331910256152765436713951587918802380066114170598976097711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917030940271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182480687505 : Int) * (-182480687505 : Int) * (840945745414314369553441 : Int) = (33299201312297463125025 : Int) * 917030940271 * 917030940271 := rfl
  have hBridge37 : (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) = N3.frac (33299201312297463125025) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082P08LogY ^ 2) = (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogY) := pow_two q11EdgeS001G013082P08LogY
  have hBridge39 : (q11EdgeS001G013082P08LogY ^ 2) = N3.frac (33299201312297463125025) (840945745414314369553441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840945745414314369553441 - (33299201312297463125025 : Int) * 1) * (840945745414314369553441 : Int) = (807646544102016906428416 : Int) * 1 * 840945745414314369553441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2)) = N3.frac (807646544102016906428416) (840945745414314369553441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324333534558518286970378558992139166117442764171823838341693323634800268589554563264920511319934432331910256152765436713951587918802380066114170598976097711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840945745414314369553441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311490794443016358870715797146611450667028011681272320373164101348953726875936872969939235935452732254059609777114776488159090818930716569874379293050535936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807646544102016906428416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625 : Int) * 840945745414314369553441 * (311490794443016358870715797146611450667028011681272320373164101348953726875936872969939235935452732254059609777114776488159090818930716569874379293050535936 : Int) = (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625 : Int) * 324333534558518286970378558992139166117442764171823838341693323634800268589554563264920511319934432331910256152765436713951587918802380066114170598976097711 * (807646544102016906428416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))) = N3.frac (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625) (311490794443016358870715797146611450667028011681272320373164101348953726875936872969939235935452732254059609777114776488159090818930716569874379293050535936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311490794443016358870715797146611450667028011681272320373164101348953726875936872969939235935452732254059609777114776488159090818930716569874379293050535936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625 : Int) * (155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 : Int) = (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625 : Int) * 1 * 311490794443016358870715797146611450667028011681272320373164101348953726875936872969939235935452732254059609777114776488159090818930716569874379293050535936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2)))) = N3.frac (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625) (155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G013082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G013082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G013082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734550252767 : Int) * 549755813888 - (367275126383 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G013082P08LogUp - q11EdgeS001G013082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734550252766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367275126383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734550252766 : Int) = (1 : Int) * 1099511627776 * (367275126383 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082P08LogUp - q11EdgeS001G013082P08LogDown) / q11EdgeS001G013082P08LogDown) = N3.frac (1) (734550252766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11978726063107700975807045921118923216637020540879228978221196945243567923115695176252277183753502240913356318361078331609810508654520 : Int) * 155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 - (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625 : Int) * 29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267) * (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) = (-439753488451190756742582574689242129780024362370067617639976437026301901837281955771546474460059264459565761319835044085020580679472087075077456964929658935 : Int) * 29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 * 155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) = N3.frac (-439753488451190756742582574689242129780024362370067617639976437026301901837281955771546474460059264459565761319835044085020580679472087075077456964929658935) (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-439753488451190756742582574689242129780024362370067617639976437026301901837281955771546474460059264459565761319835044085020580679472087075077456964929658935 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776) * (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 : Int) = (150646158377527802075185990556594334524529565191936768473574656569325680231893909871616545188036413005877311481600978660751572244618204762375814169494189667502742719056221 : Int) * 1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) + ((q11EdgeS001G013082P08LogK : Rat) * L2.lo)) = N3.frac (150646158377527802075185990556594334524529565191936768473574656569325680231893909871616545188036413005877311481600978660751572244618204762375814169494189667502742719056221) (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11978726063107700975807045921118923216637020540879228978221196945243567923115695176252277183753502240913356318361078331609810508654520 : Int) * 155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 + (248782490126812610978863424721548435323950690993615385598339826695990529735752093514693630694612323167756458892952069470371598349471786500244140625 : Int) * 29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267) * (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) = (-439753484968235894967206020985154183678346267834757943729361038649544328093414539471017165254348434734993236971244619583691608094269710182472445961511690185 : Int) * 29697138367353243384931908840441164845480119988106674377841484332616502558981780761801521214745404291970748179807099245917478969555267 * 155745397221508179435357898573305725333514005840636160186582050674476863437968436484969617967726366127029804888557388244079545409465358284937189646525267968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) = N3.frac (-439753484968235894967206020985154183678346267834757943729361038649544328093414539471017165254348434734993236971244619583691608094269710182472445961511690185) (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734550252766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-439753484968235894967206020985154183678346267834757943729361038649544328093414539471017165254348434734993236971244619583691608094269710182472445961511690185 : Int) * 734550252766 + (1 : Int) * 1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776) * (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) = (-439753484966751697287816126999201475167433708297611971263707813044748397070512031664754159471869546011672431683677348033775412965835187026818538744876949449 : Int) * 1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 * 734550252766 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) + ((q11EdgeS001G013082P08LogUp - q11EdgeS001G013082P08LogDown) / q11EdgeS001G013082P08LogDown)) = N3.frac (-439753484966751697287816126999201475167433708297611971263707813044748397070512031664754159471869546011672431683677348033775412965835187026818538744876949449) (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-439753484966751697287816126999201475167433708297611971263707813044748397070512031664754159471869546011672431683677348033775412965835187026818538744876949449 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776) * (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 : Int) = (150646160039037821118086393326918665745460694343504602590321188066536162775875461262032525065630167537398210759255521876567295829678706703087538945723555490292202103748259 : Int) * 1090217780550557256047505290013140077334598040884453121306074354721338044065779055394787325774084562889208634219901717708556817866257507994560327525676875776 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) + ((q11EdgeS001G013082P08LogUp - q11EdgeS001G013082P08LogDown) / q11EdgeS001G013082P08LogDown)) + ((q11EdgeS001G013082P08LogK : Rat) * L2.hi)) = N3.frac (150646160039037821118086393326918665745460694343504602590321188066536162775875461262032525065630167537398210759255521876567295829678706703087538945723555490292202103748259) (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318621102459 : Int) * 519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 ≤ (150646158377527802075185990556594334524529565191936768473574656569325680231893909871616545188036413005877311481600978660751572244618204762375814169494189667502742719056221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142458508900190512829850450859553292640636223652485277387123205359836648171432054416988629152386425728040673810151766160564839843718771464031772649828855974037806169194496 rfl
  have hInt115 : (150646158377527802075185990556594334524529565191936768473574656569325680231893909871616545188036413005877311481600978660751572244618204762375814169494189667502742719056221 : Int) * 1099511627776 < ((318621102459 : Int)+1) * 519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377397839400055371134452227254927716525412799443815382415349078347466420020944585614247697911214382839582767037198219776819201878701686373340209698459144025962193830805503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) + ((q11EdgeS001G013082P08LogK : Rat) * L2.lo))) = N3.frac (318621102459) 1099511627776 := root129_rdn_cert (318621102459 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318621105974 : Int)-1) * 519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 < (150646160039037821118086393326918665745460694343504602590321188066536162775875461262032525065630167537398210759255521876567295829678706703087538945723555490292202103748259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216836185828333688515564844757850378974404175438692799199470323120444101549989105627705602663065384836558930845585088858189111533785483619345168113216900971819884016041983 rfl
  have hInt119 : (150646160039037821118086393326918665745460694343504602590321188066536162775875461262032525065630167537398210759255521876567295829678706703087538945723555490292202103748259 : Int) * 1099511627776 ≤ (318621105974 : Int) * 519856348300245883964302678114481009166049023096300659802472283707303068192376640031236327063600808567623440847349985937384041722420457837371982348288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303020162471912195448737833356630630191644847657607860603001960586858966642387534403530724400535423731064510001764897079194930188634974218026814235071099028180115983958016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) + ((q11EdgeS001G013082P08LogUp - q11EdgeS001G013082P08LogDown) / q11EdgeS001G013082P08LogDown)) + ((q11EdgeS001G013082P08LogK : Rat) * L2.hi))) = N3.frac (318621105974) 1099511627776 := root129_rup_cert (318621105974 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082P08LogPositive.lo = N3.frac (318621102459) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G013082P08LogPositive.hi = N3.frac (159310552987) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318621102459 : Int) * 1099511627776 = (318621102459 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) + ((q11EdgeS001G013082P08LogK : Rat) * L2.lo))) = q11EdgeS001G013082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318621105974 : Int) * 549755813888 = (159310552987 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082P08LogY * q11EdgeS001G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P08LogY) * q11EdgeS001G013082P08LogP6) / ((1 : Rat) - (q11EdgeS001G013082P08LogY ^ 2))))) + ((q11EdgeS001G013082P08LogUp - q11EdgeS001G013082P08LogDown) / q11EdgeS001G013082P08LogDown)) + ((q11EdgeS001G013082P08LogK : Rat) * L2.hi))) = q11EdgeS001G013082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082P08LogValue : QI := ⟨((318621102459 : Rat) / 1099511627776), ((159310552987 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082P08LogValue_exact : logI q11EdgeS001G013082P08LogArgument = q11EdgeS001G013082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P08LogArgument q11EdgeS001G013082P08LogK q11EdgeS001G013082P08LogPositive q11EdgeS001G013082P08LogValue q11EdgeS001G013082P08LogK_exact q11EdgeS001G013082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P08LogArgument = N3.frac (8182663137761488014419727363999390048881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (8182663137761488014419727363999390048881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8182663137761488014419727363999390048880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P08LogPositive.lo = N3.frac (318621102459) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082P08LogPositive.hi = N3.frac (159310552987) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G013082P08LogValue.lo = N3.frac (318621102459) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082P08LogValue.hi = N3.frac (159310552987) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318621102459 : Int) * 1099511627776 = (318621102459 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082P08LogPositive.lo = q11EdgeS001G013082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159310552987 : Int) * 549755813888 = (159310552987 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G013082P08LogPositive.hi = q11EdgeS001G013082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P08AtanMagnitude : Rat := ((90159352424743440359 : Rat) / 7345359631250000000)
def q11EdgeS001G013082P08AtanReduced : Rat := ((7345359631250000000 : Rat) / 90159352424743440359)
def q11EdgeS001G013082P08AtanRatio : Rat := ((7345359631250000000 : Rat) / 90159352424743440359)
def q11EdgeS001G013082P08AtanDown : Rat := ((22394538413 : Rat) / 274877906944)
def q11EdgeS001G013082P08AtanUp : Rat := ((89578153653 : Rat) / 1099511627776)
def q11EdgeS001G013082P08AtanIndex : Nat := 0
theorem q11EdgeS001G013082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P08AtanArgument = q11EdgeS001G013082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P08AtanArgument = N3.frac (90159352424743440359) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (90159352424743440359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90159352424743440359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P08AtanMagnitude = N3.frac (90159352424743440359) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (90159352424743440359 : Int) * 7345359631250000000 = (90159352424743440359 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082P08AtanArgument = q11EdgeS001G013082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P08AtanMagnitude = q11EdgeS001G013082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P08AtanMagnitude = N3.frac (90159352424743440359) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (90159352424743440359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82813992793493440358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (90159352424743440359 : Int) = (7345359631250000000 : Int) * 1 * (90159352424743440359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P08AtanMagnitude) = N3.frac (7345359631250000000) (90159352424743440359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P08AtanReduced = N3.frac (7345359631250000000) (90159352424743440359) := rfl
  have hInt14 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 90159352424743440359 = (7345359631250000000 : Int) * 90159352424743440359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P08AtanMagnitude) = q11EdgeS001G013082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P08AtanIndex_exact : atIdx q11EdgeS001G013082P08AtanReduced = q11EdgeS001G013082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P08AtanReduced = N3.frac (7345359631250000000) (90159352424743440359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (90159352424743440359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90159352424743440358 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 90159352424743440359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31396475374743440358 rfl
  have hBridge13 : q11EdgeS001G013082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P08AtanIndex]
theorem q11EdgeS001G013082P08AtanRatio_exact : (q11EdgeS001G013082P08AtanReduced - (q11EdgeS001G013082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P08AtanReduced * ((q11EdgeS001G013082P08AtanIndex : Rat) / 4)) = q11EdgeS001G013082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P08AtanReduced = N3.frac (7345359631250000000) (90159352424743440359) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 90159352424743440359) * (90159352424743440359 : Int) = (7345359631250000000 : Int) * 90159352424743440359 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P08AtanReduced - ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (90159352424743440359) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 90159352424743440359 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P08AtanReduced * ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P08AtanReduced * ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (90159352424743440359 : Int) = (7345359631250000000 : Int) * 90159352424743440359 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P08AtanReduced - ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P08AtanReduced * ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (90159352424743440359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P08AtanRatio = N3.frac (7345359631250000000) (90159352424743440359) := rfl
  have hInt35 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (90159352424743440359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 90159352424743440359 = (7345359631250000000 : Int) * 90159352424743440359 := rfl
  have hBridge38 : ((q11EdgeS001G013082P08AtanReduced - ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P08AtanReduced * ((q11EdgeS001G013082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P08AtanDown_exact : rdn q11EdgeS001G013082P08AtanRatio = q11EdgeS001G013082P08AtanDown := by
  have hBridge1 : q11EdgeS001G013082P08AtanRatio = N3.frac (7345359631250000000) (90159352424743440359) := rfl
  have hInt2 : 0 < (90159352424743440359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89578153652 : Int) * 90159352424743440359 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87319950442399958932 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((89578153652 : Int)+1) * 90159352424743440359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839401982343481426 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P08AtanRatio) = N3.frac (89578153652) 1099511627776 := root129_rdn_cert (89578153652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89578153652 : Int) * 274877906944 = (22394538413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P08AtanRatio) = q11EdgeS001G013082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P08AtanUp_exact : rup q11EdgeS001G013082P08AtanRatio = q11EdgeS001G013082P08AtanUp := by
  have hBridge1 : q11EdgeS001G013082P08AtanRatio = N3.frac (7345359631250000000) (90159352424743440359) := rfl
  have hInt2 : 0 < (90159352424743440359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89578153653 : Int)-1) * 90159352424743440359 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87319950442399958931 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (89578153653 : Int) * 90159352424743440359 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839401982343481427 rfl
  have hBridge5 : (rup q11EdgeS001G013082P08AtanRatio) = N3.frac (89578153653) 1099511627776 := root129_rup_cert (89578153653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P08AtanUp = N3.frac (89578153653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89578153653 : Int) * 1099511627776 = (89578153653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P08AtanRatio) = q11EdgeS001G013082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P08AtanH0 : Rat := ((8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G013082P08AtanH1 : Rat := ((37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G013082P08AtanH2 : Rat := ((297521907981844303522544357737725436605437152503840678322276614021684253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G013082P08AtanH3 : Rat := ((562288137926742385017204027568999728932669330479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G013082P08AtanH4 : Rat := ((826622862828475564583375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G013082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P08AtanP1 : Rat := ((501515350731332558569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G013082P08AtanP2 : Rat := ((251517647019171508689102379523079815327761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G013082P08AtanP3 : Rat := ((126139960959939300210028536696579265046637457961801475464134009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G013082P08AtanP4 : Rat := ((63261126762060554510213716824908362727419572189494116839270032890162551595857273121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G013082P08AtanP5 : Rat := ((31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G013082P08AtanP6 : Rat := ((15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G013082P08AtanH6_exact : hsum (-q11EdgeS001G013082P08AtanDown ^ 2) 6 0 = q11EdgeS001G013082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge8 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (-501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P08AtanH5_exact : hsum (-q11EdgeS001G013082P08AtanDown ^ 2) 5 1 = q11EdgeS001G013082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge8 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (-501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-501515350731332558569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH6)) = q11EdgeS001G013082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P08AtanDown ^ 2) 5 0 q11EdgeS001G013082P08AtanH6 q11EdgeS001G013082P08AtanH5 q11EdgeS001G013082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f72efb0ec1355fbb : q11EdgeS001G013082P08AtanH4 = N3.frac (826622862828475564583375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanH4_exact : hsum (-q11EdgeS001G013082P08AtanDown ^ 2) 4 2 = q11EdgeS001G013082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge8 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (-501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P08AtanH4 = N3.frac (826622862828475564583375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f72efb0ec1355fbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-501515350731332558569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-501515350731332558569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH5) = N3.frac (-501515350731332558569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-501515350731332558569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826622862828475564583375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH5)) = N3.frac (826622862828475564583375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826622862828475564583375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826622862828475564583375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH5)) = q11EdgeS001G013082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P08AtanDown ^ 2) 4 1 q11EdgeS001G013082P08AtanH5 q11EdgeS001G013082P08AtanH4 q11EdgeS001G013082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d35a04bd0ef36dc : q11EdgeS001G013082P08AtanH3 = N3.frac (562288137926742385017204027568999728932669330479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanH3_exact : hsum (-q11EdgeS001G013082P08AtanDown ^ 2) 3 3 = q11EdgeS001G013082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge8 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (-501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P08AtanH3 = N3.frac (562288137926742385017204027568999728932669330479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d35a04bd0ef36dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P08AtanH4 = N3.frac (826622862828475564583375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f72efb0ec1355fbb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-501515350731332558569 : Int) * (826622862828475564583375 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-414564054973961125982459476142906439271190375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH4) = N3.frac (-414564054973961125982459476142906439271190375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-414564054973961125982459476142906439271190375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562288137926742385017204027568999728932669330479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH4)) = N3.frac (562288137926742385017204027568999728932669330479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562288137926742385017204027568999728932669330479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562288137926742385017204027568999728932669330479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH4)) = q11EdgeS001G013082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P08AtanDown ^ 2) 3 2 q11EdgeS001G013082P08AtanH4 q11EdgeS001G013082P08AtanH3 q11EdgeS001G013082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e4c8d4014df72752 : q11EdgeS001G013082P08AtanH2 = N3.frac (297521907981844303522544357737725436605437152503840678322276614021684253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanH2_exact : hsum (-q11EdgeS001G013082P08AtanDown ^ 2) 2 4 = q11EdgeS001G013082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge8 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (-501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P08AtanH2 = N3.frac (297521907981844303522544357737725436605437152503840678322276614021684253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4c8d4014df72752
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P08AtanH3 = N3.frac (562288137926742385017204027568999728932669330479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d35a04bd0ef36dc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-501515350731332558569 : Int) * (562288137926742385017204027568999728932669330479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-281996132704398104144701109429645660770300970657837869640043284324551 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH3) = N3.frac (-281996132704398104144701109429645660770300970657837869640043284324551) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-281996132704398104144701109429645660770300970657837869640043284324551 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297521907981844303522544357737725436605437152503840678322276614021684253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH3)) = N3.frac (297521907981844303522544357737725436605437152503840678322276614021684253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297521907981844303522544357737725436605437152503840678322276614021684253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297521907981844303522544357737725436605437152503840678322276614021684253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH3)) = q11EdgeS001G013082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P08AtanDown ^ 2) 2 3 q11EdgeS001G013082P08AtanH3 q11EdgeS001G013082P08AtanH2 q11EdgeS001G013082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f320641cf57666e6 : q11EdgeS001G013082P08AtanH1 = N3.frac (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanH1_exact : hsum (-q11EdgeS001G013082P08AtanDown ^ 2) 1 5 = q11EdgeS001G013082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge8 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (-501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P08AtanH1 = N3.frac (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f320641cf57666e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P08AtanH2 = N3.frac (297521907981844303522544357737725436605437152503840678322276614021684253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4c8d4014df72752
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-501515350731332558569 : Int) * (297521907981844303522544357737725436605437152503840678322276614021684253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-149211804031769897721307844155900765060204201648053997010397616754470936214215955593147513957 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH2) = N3.frac (-149211804031769897721307844155900765060204201648053997010397616754470936214215955593147513957) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-149211804031769897721307844155900765060204201648053997010397616754470936214215955593147513957 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH2)) = N3.frac (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH2)) = q11EdgeS001G013082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P08AtanDown ^ 2) 1 4 q11EdgeS001G013082P08AtanH2 q11EdgeS001G013082P08AtanH1 q11EdgeS001G013082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ff5ae62985eb160 : q11EdgeS001G013082P08AtanH0 = N3.frac (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanH0_exact : hsum (-q11EdgeS001G013082P08AtanDown ^ 2) 0 6 = q11EdgeS001G013082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge8 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (-501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P08AtanH0 = N3.frac (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1ff5ae62985eb160
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P08AtanH1 = N3.frac (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f320641cf57666e6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-501515350731332558569 : Int) * (37495213038629532976519568477649407651170931713298447914745477887314495483412246374676035994523 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-18804424917814323836686418551960924070924809316519092899066485179361182888189234585127155968185420440415244060717587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH1) = N3.frac (-18804424917814323836686418551960924070924809316519092899066485179361182888189234585127155968185420440415244060717587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-18804424917814323836686418551960924070924809316519092899066485179361182888189234585127155968185420440415244060717587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH1)) = N3.frac (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P08AtanDown ^ 2)) * q11EdgeS001G013082P08AtanH1)) = q11EdgeS001G013082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P08AtanDown ^ 2) 0 5 q11EdgeS001G013082P08AtanH1 q11EdgeS001G013082P08AtanH0 q11EdgeS001G013082P08AtanH1_exact hBridge33
theorem q11EdgeS001G013082P08AtanP0_exact : (q11EdgeS001G013082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c9193628e905512 : q11EdgeS001G013082P08AtanP1 = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanP1_exact : (q11EdgeS001G013082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P08AtanP1 = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6c9193628e905512
  have hBridge2 : q11EdgeS001G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge10 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (501515350731332558569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08AtanP0 * (q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (501515350731332558569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (501515350731332558569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P08AtanP0 * (q11EdgeS001G013082P08AtanDown ^ 2)) = q11EdgeS001G013082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08AtanDown ^ 2) 0 q11EdgeS001G013082P08AtanP0 q11EdgeS001G013082P08AtanP1 q11EdgeS001G013082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_40583ffa9a5a4fc8 : q11EdgeS001G013082P08AtanP2 = N3.frac (251517647019171508689102379523079815327761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanP2_exact : (q11EdgeS001G013082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P08AtanP2 = N3.frac (251517647019171508689102379523079815327761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40583ffa9a5a4fc8
  have hBridge2 : q11EdgeS001G013082P08AtanP1 = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6c9193628e905512
  have hBridge3 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge10 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (501515350731332558569 : Int) * (501515350731332558569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (251517647019171508689102379523079815327761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08AtanP1 * (q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (251517647019171508689102379523079815327761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251517647019171508689102379523079815327761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (251517647019171508689102379523079815327761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P08AtanP1 * (q11EdgeS001G013082P08AtanDown ^ 2)) = q11EdgeS001G013082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08AtanDown ^ 2) 1 q11EdgeS001G013082P08AtanP1 q11EdgeS001G013082P08AtanP2 q11EdgeS001G013082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e82faad2241bfe14 : q11EdgeS001G013082P08AtanP3 = N3.frac (126139960959939300210028536696579265046637457961801475464134009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanP3_exact : (q11EdgeS001G013082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P08AtanP3 = N3.frac (126139960959939300210028536696579265046637457961801475464134009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e82faad2241bfe14
  have hBridge2 : q11EdgeS001G013082P08AtanP2 = N3.frac (251517647019171508689102379523079815327761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40583ffa9a5a4fc8
  have hBridge3 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge10 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251517647019171508689102379523079815327761 : Int) * (501515350731332558569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (126139960959939300210028536696579265046637457961801475464134009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08AtanP2 * (q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (126139960959939300210028536696579265046637457961801475464134009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126139960959939300210028536696579265046637457961801475464134009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (126139960959939300210028536696579265046637457961801475464134009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P08AtanP2 * (q11EdgeS001G013082P08AtanDown ^ 2)) = q11EdgeS001G013082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08AtanDown ^ 2) 2 q11EdgeS001G013082P08AtanP2 q11EdgeS001G013082P08AtanP3 q11EdgeS001G013082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_264ef75dc933638d : q11EdgeS001G013082P08AtanP4 = N3.frac (63261126762060554510213716824908362727419572189494116839270032890162551595857273121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanP4_exact : (q11EdgeS001G013082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P08AtanP4 = N3.frac (63261126762060554510213716824908362727419572189494116839270032890162551595857273121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_264ef75dc933638d
  have hBridge2 : q11EdgeS001G013082P08AtanP3 = N3.frac (126139960959939300210028536696579265046637457961801475464134009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e82faad2241bfe14
  have hBridge3 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge10 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126139960959939300210028536696579265046637457961801475464134009 : Int) * (501515350731332558569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (63261126762060554510213716824908362727419572189494116839270032890162551595857273121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08AtanP3 * (q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (63261126762060554510213716824908362727419572189494116839270032890162551595857273121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63261126762060554510213716824908362727419572189494116839270032890162551595857273121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (63261126762060554510213716824908362727419572189494116839270032890162551595857273121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P08AtanP3 * (q11EdgeS001G013082P08AtanDown ^ 2)) = q11EdgeS001G013082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08AtanDown ^ 2) 3 q11EdgeS001G013082P08AtanP3 q11EdgeS001G013082P08AtanP4 q11EdgeS001G013082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a317664b6498bed : q11EdgeS001G013082P08AtanP5 = N3.frac (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanP5_exact : (q11EdgeS001G013082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P08AtanP5 = N3.frac (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a317664b6498bed
  have hBridge2 : q11EdgeS001G013082P08AtanP4 = N3.frac (63261126762060554510213716824908362727419572189494116839270032890162551595857273121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_264ef75dc933638d
  have hBridge3 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge10 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63261126762060554510213716824908362727419572189494116839270032890162551595857273121 : Int) * (501515350731332558569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08AtanP4 * (q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P08AtanP4 * (q11EdgeS001G013082P08AtanDown ^ 2)) = q11EdgeS001G013082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08AtanDown ^ 2) 4 q11EdgeS001G013082P08AtanP4 q11EdgeS001G013082P08AtanP5 q11EdgeS001G013082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_51a3b9f4131d864c : q11EdgeS001G013082P08AtanP6 = N3.frac (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanP6_exact : (q11EdgeS001G013082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P08AtanP6 = N3.frac (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_51a3b9f4131d864c
  have hBridge2 : q11EdgeS001G013082P08AtanP5 = N3.frac (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a317664b6498bed
  have hBridge3 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22394538413 : Int) * (22394538413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (501515350731332558569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P08AtanDown ^ 2) = (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanDown) := pow_two q11EdgeS001G013082P08AtanDown
  have hBridge10 : (q11EdgeS001G013082P08AtanDown ^ 2) = N3.frac (501515350731332558569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31726426175734087409239494576710296419728257245872879190097534059257764108340779488231680962528361923849 : Int) * (501515350731332558569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P08AtanP5 * (q11EdgeS001G013082P08AtanDown ^ 2)) = N3.frac (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P08AtanP5 * (q11EdgeS001G013082P08AtanDown ^ 2)) = q11EdgeS001G013082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P08AtanDown ^ 2) 5 q11EdgeS001G013082P08AtanP5 q11EdgeS001G013082P08AtanP6 q11EdgeS001G013082P08AtanP5_exact hBridge19
def q11EdgeS001G013082P08AtanSeries : QI := ⟨((14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Rat) / (3465 * 2 ^ 494)), ((14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G013082P08AtanShifted : QI := ⟨((14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Rat) / (3465 * 2 ^ 494)), ((14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G013082P08AtanPositive : QI := ⟨((5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851 : Rat) / (66089630126953125 * 2 ^ 494)), ((5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS001G013082P08AtanValue : QI := ⟨((1637728078627 : Rat) / 1099511627776), ((1637728078629 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_da59c259b8ea2979 : q11EdgeS001G013082P08AtanSeries.lo = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf1954fbac7c6c19 : q11EdgeS001G013082P08AtanSeries.hi = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanSeries_exact : atser q11EdgeS001G013082P08AtanRatio = q11EdgeS001G013082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P08AtanRatio q11EdgeS001G013082P08AtanDown q11EdgeS001G013082P08AtanUp q11EdgeS001G013082P08AtanH0 q11EdgeS001G013082P08AtanP6 q11EdgeS001G013082P08AtanSeries
    q11EdgeS001G013082P08AtanDown_exact q11EdgeS001G013082P08AtanUp_exact q11EdgeS001G013082P08AtanH0_exact q11EdgeS001G013082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P08AtanDown = N3.frac (22394538413) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G013082P08AtanUp = N3.frac (89578153653) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P08AtanH0 = N3.frac (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1ff5ae62985eb160
  have hBridge7 : q11EdgeS001G013082P08AtanP6 = N3.frac (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_51a3b9f4131d864c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (22394538413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22394538413 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22394538413 : Int) * (8514192541988865080572493203135390440591656226443654201128485805177602938251675438449274879855329123021770130090102253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (190671411937247754465155039068796913261582839810383040387260703312575063287938812667960903448916127928268633813558802055906344489 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanH0) = N3.frac (190671411937247754465155039068796913261582839810383040387260703312575063287938812667960903448916127928268633813558802055906344489) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22394538413 : Int) * (15911289750975010783325442523249374296813704557280239761861107381686244419226565030744451535499057978935400123146928310412081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (356325989528583083190270842467131758268209370212845488152848541629890453360076186331049145898350487034582962903338816490480535813767453 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanP6) = N3.frac (356325989528583083190270842467131758268209370212845488152848541629890453360076186331049145898350487034582962903338816490480535813767453) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (356325989528583083190270842467131758268209370212845488152848541629890453360076186331049145898350487034582962903338816490480535813767453 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (27409691502198698706943910959010135251400720785603499088680657048453111796928937410080703530642345156506381761795293576190810447212881 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanP6) / (13 : Rat)) = N3.frac (27409691502198698706943910959010135251400720785603499088680657048453111796928937410080703530642345156506381761795293576190810447212881) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((190671411937247754465155039068796913261582839810383040387260703312575063287938812667960903448916127928268633813558802055906344489 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (27409691502198698706943910959010135251400720785603499088680657048453111796928937410080703530642345156506381761795293576190810447212881 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanH0) - ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanP6) / (13 : Rat))) = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((190671411937247754465155039068796913261582839810383040387260703312575063287938812667960903448916127928268633813558802055906344489 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (27409691502198698706943910959010135251400720785603499088680657048453111796928937410080703530642345156506381761795293576190810447212881 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (14406724559582334395315452913784346398864516513573405952780071562464252373009769846946549780457743426119106253403438875044342655606952777799777143374169 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanH0) + ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanP6) / (13 : Rat))) = N3.frac (14406724559582334395315452913784346398864516513573405952780071562464252373009769846946549780457743426119106253403438875044342655606952777799777143374169) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89578153653 : Int) * 274877906944 - (22394538413 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G013082P08AtanUp - q11EdgeS001G013082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((14406724559582334395315452913784346398864516513573405952780071562464252373009769846946549780457743426119106253403438875044342655606952777799777143374169 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanH0) + ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P08AtanUp - q11EdgeS001G013082P08AtanDown)) = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P08AtanSeries.lo = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da59c259b8ea2979
  have hBridge52 : q11EdgeS001G013082P08AtanSeries.hi = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf1954fbac7c6c19
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanH0) - ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanP6) / (13 : Rat))) = q11EdgeS001G013082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanH0) + ((q11EdgeS001G013082P08AtanDown * q11EdgeS001G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P08AtanUp - q11EdgeS001G013082P08AtanDown)) = q11EdgeS001G013082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1145cb3e4196552 : q11EdgeS001G013082P08AtanShifted.lo = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7327bf802d0d8540 : q11EdgeS001G013082P08AtanShifted.hi = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanShifted_exact : atanS q11EdgeS001G013082P08AtanReduced = q11EdgeS001G013082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P08AtanReduced q11EdgeS001G013082P08AtanRatio q11EdgeS001G013082P08AtanIndex q11EdgeS001G013082P08AtanSeries q11EdgeS001G013082P08AtanShifted
    q11EdgeS001G013082P08AtanIndex_exact q11EdgeS001G013082P08AtanRatio_exact q11EdgeS001G013082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P08AtanSeries.lo = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da59c259b8ea2979
  have hBridge5 : q11EdgeS001G013082P08AtanSeries.hi = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf1954fbac7c6c19
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P08AtanSeries.lo) = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P08AtanSeries.hi) = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P08AtanShifted.lo = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1145cb3e4196552
  have hBridge17 : q11EdgeS001G013082P08AtanShifted.hi = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7327bf802d0d8540
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P08AtanSeries.lo) = q11EdgeS001G013082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P08AtanSeries.hi) = q11EdgeS001G013082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7adffefe6e91fb0e : q11EdgeS001G013082P08AtanPositive.lo = N3.frac (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f83fba14c8556c90 : q11EdgeS001G013082P08AtanPositive.hi = N3.frac (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P08AtanPositive_exact : atanP q11EdgeS001G013082P08AtanMagnitude = q11EdgeS001G013082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P08AtanMagnitude q11EdgeS001G013082P08AtanReduced q11EdgeS001G013082P08AtanShifted q11EdgeS001G013082P08AtanPositive
    q11EdgeS001G013082P08AtanReduced_exact q11EdgeS001G013082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P08AtanMagnitude = N3.frac (90159352424743440359) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (90159352424743440359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82813992793493440358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P08AtanShifted.lo = N3.frac (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1145cb3e4196552
  have hBridge24 : q11EdgeS001G013082P08AtanShifted.hi = N3.frac (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7327bf802d0d8540
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (14406724559743518150815246697832564446501760399111669460926091215512275639580068415478576903934559553525390461702193571835748243225493411056938729488729 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P08AtanShifted.hi) = N3.frac (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (14406724559582144446153342676802307277561570573336113745785027330215567816056424066881797062921491566843638901951504285818733414222469775483377958108839 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P08AtanShifted.lo) = N3.frac (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P08AtanPositive.lo = N3.frac (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7adffefe6e91fb0e
  have hBridge46 : q11EdgeS001G013082P08AtanPositive.hi = N3.frac (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f83fba14c8556c90
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P08AtanShifted.hi) = q11EdgeS001G013082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P08AtanShifted.lo) = q11EdgeS001G013082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P08AtanValue_exact : atanI q11EdgeS001G013082P08AtanArgument = q11EdgeS001G013082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P08AtanArgument q11EdgeS001G013082P08AtanMagnitude q11EdgeS001G013082P08AtanPositive q11EdgeS001G013082P08AtanValue
    q11EdgeS001G013082P08AtanMagnitude_exact q11EdgeS001G013082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P08AtanArgument = N3.frac (90159352424743440359) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (90159352424743440359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90159352424743440359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P08AtanPositive.lo = N3.frac (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7adffefe6e91fb0e
  have hBridge10 : q11EdgeS001G013082P08AtanPositive.hi = N3.frac (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f83fba14c8556c90
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1637728078627 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 788004502001519050086245162357765875519036131276798394568449574181254777428904651351645462930716762046910764898099337602869723975339055007941198702414229099696357376 rfl
  have hInt13 : (5034926647197704182181252906553041268995286489616411387631235566859519440616928605033981880154181442956136818020213243877313449204740855236962774553013006389939995851 : Int) * 1099511627776 < ((1637728078627 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2592263850137516287956640588027647014924367795077615679721231321163093058511872809184873489292720637974589333956798771251107537189890291425276132497585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P08AtanPositive.lo) = N3.frac (1637728078627) 1099511627776 := root129_rdn_cert (1637728078627 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1637728078629 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 791988043236918918060257815554521367637517128803909439397439955544341031970832507899438164610763609627514192313132210928852363197053778360872546248171266622128914431 rfl
  have hInt17 : (5034926647200782141347741956234388018274234397406110739741019875563265460869427965256339221159848693652254920741663097007811399776129901818631204624477313827672488757 : Int) * 1099511627776 ≤ (1637728078629 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2588280308902116419982627934830891522805886797550504634892240939800006803969944952637080787612673790393985906541765897925124897968175568072344784951828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS001G013082P08AtanPositive.hi) = N3.frac (1637728078629) 1099511627776 := root129_rup_cert (1637728078629 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P08AtanValue.lo = N3.frac (1637728078627) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082P08AtanValue.hi = N3.frac (1637728078629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637728078627 : Int) * 1099511627776 = (1637728078627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P08AtanPositive.lo) = q11EdgeS001G013082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637728078629 : Int) * 1099511627776 = (1637728078629 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P08AtanPositive.hi) = q11EdgeS001G013082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P08 : EV := ⟨⟨((-464741193489 : Rat) / 549755813888), ((-116185298119 : Rat) / 137438953472)⟩, ⟨((318621102459 : Rat) / 2199023255552), ((159310552987 : Rat) / 1099511627776)⟩, ⟨((1637728078627 : Rat) / 1099511627776), ((1637728078629 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082P08AtU_exact : edge q11EdgeS001G013082P08U q11EdgeS001G013082Y = q11EdgeS001G013082P08 := by
  refine q11Edge082_exact q11EdgeS001G013082P08U q11EdgeS001G013082Y q11EdgeS001G013082P08LogArgument q11EdgeS001G013082P08AtanArgument q11EdgeS001G013082P08LogValue q11EdgeS001G013082P08AtanValue q11EdgeS001G013082P08
    q11EdgeS001G013082P08LogArgument_exact q11EdgeS001G013082P08AtanArgument_exact q11EdgeS001G013082P08LogValue_exact q11EdgeS001G013082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P08U = N3.frac (90159352424743440359) (78256693740363205000) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (78256693740363205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78256693740363204999 rfl
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (90159352424743440359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90159352424743440359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P08LogValue.lo = N3.frac (318621102459) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082P08LogValue.hi = N3.frac (159310552987) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318621102459 : Int) * (2199023255552 : Int) = (318621102459 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.lo) = N3.frac (318621102459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159310552987 : Int) * (1099511627776 : Int) = (159310552987 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.hi) = N3.frac (159310552987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P08AtanValue.lo = N3.frac (1637728078627) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082P08AtanValue.hi = N3.frac (1637728078629) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318621102459 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880402153093 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880402153093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90159352424743440359 : Int) * (-1880402153093 : Int) * (172088289437669314886012764160000 : Int) = (-169535840420958155499191832880387 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169535840420958155499191832880387) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1637728078627 : Int) * (1075551808985433218037579776 : Int) = (150371271446392396578671875 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.lo) = N3.frac (150371271446392396578671875) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169535840420958155499191832880387 : Int) * 1075551808985433218037579776 + (150371271446392396578671875 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-145476436989535372046604332880387 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.lo)) = N3.frac (-145476436989535372046604332880387) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159310552987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940201074789 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940201074789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (90159352424743440359 : Int) * (-940201074789 : Int) * (86044144718834657443006382080000 : Int) = (-84767920052024015863109320009251 : Int) * 78256693740363205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.hi) - (1 : Rat))) = N3.frac (-84767920052024015863109320009251) (86044144718834657443006382080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1637728078629 : Int) * (1075551808985433218037579776 : Int) = (150371271446576030569453125 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.hi) = N3.frac (150371271446576030569453125) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-84767920052024015863109320009251 : Int) * 1075551808985433218037579776 + (150371271446576030569453125 : Int) * 86044144718834657443006382080000) * (86044144718834657443006382080000 : Int) = (-72738218336297933417553070009251 : Int) * 86044144718834657443006382080000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.hi)) = N3.frac (-72738218336297933417553070009251) (86044144718834657443006382080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-929482386978 : Int) * 172088289437669314886012764160000 ≤ (-145476436989535372046604332880387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69086152385353437683700033650688 rfl
  have hInt80 : (-145476436989535372046604332880387 : Int) * 1099511627776 < ((-929482386978 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103002137052315877202312730509311 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.lo))) = N3.frac (-929482386978) 1099511627776 := root129_rdn_cert (-929482386978 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86044144718834657443006382080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-929482384952 : Int)-1) * 86044144718834657443006382080000 < (-72738218336297933417553070009251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34485661359701989380706453684223 rfl
  have hInt84 : (-72738218336297933417553070009251 : Int) * 1099511627776 ≤ (-929482384952 : Int) * 86044144718834657443006382080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51558483359132668062299928395776 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.hi))) = N3.frac (-929482384952) 1099511627776 := root129_rup_cert (-929482384952 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P08.g.lo = N3.frac (-464741193489) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-929482386978 : Int) * 549755813888 = (-464741193489 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.lo))) = q11EdgeS001G013082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P08.g.hi = N3.frac (-116185298119) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-929482384952 : Int) * 137438953472 = (-116185298119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P08AtanValue.hi))) = q11EdgeS001G013082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P08.l.lo = N3.frac (318621102459) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318621102459 : Int) * 2199023255552 = (318621102459 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.lo) = q11EdgeS001G013082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P08.l.hi = N3.frac (159310552987) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159310552987 : Int) * 1099511627776 = (159310552987 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P08LogValue.hi) = q11EdgeS001G013082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P08.a.lo = N3.frac (1637728078627) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637728078627 : Int) * 1099511627776 = (1637728078627 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082P08AtanValue.lo = q11EdgeS001G013082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P08.a.hi = N3.frac (1637728078629) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637728078629 : Int) * 1099511627776 = (1637728078629 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082P08AtanValue.hi = q11EdgeS001G013082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P08_exact : edge (q11EdgeS001G013082X - pinnedEdge 8) q11EdgeS001G013082Y = q11EdgeS001G013082P08 := by
  rw [q11EdgeS001G013082P08U_exact]
  exact q11EdgeS001G013082P08AtU_exact

end Li2Lean.P0.Q11Data
end
