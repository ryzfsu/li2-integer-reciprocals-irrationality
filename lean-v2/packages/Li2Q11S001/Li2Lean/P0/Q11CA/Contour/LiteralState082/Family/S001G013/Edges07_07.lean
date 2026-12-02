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
def q11EdgeS001G013082P07U : Rat := ((12492679892786105123 : Rat) / 9782086717545400625)
def q11EdgeS001G013082P07LogArgument : Rat := ((156910086967878456240452323758906845129 : Rat) / 95689220549578150507809458091750390625)
def q11EdgeS001G013082P07AtanArgument : Rat := ((12492679892786105123 : Rat) / 918169953906250000)
theorem q11EdgeS001G013082P07U_exact : q11EdgeS001G013082X - pinnedEdge 7 = q11EdgeS001G013082P07U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (36 : Int) * 78256693740363205000) * (9782086717545400625 : Int) = (12492679892786105123 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 7) = N3.frac (12492679892786105123) (9782086717545400625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P07U = N3.frac (12492679892786105123) (9782086717545400625) := rfl
  have hInt9 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12492679892786105123 : Int) * 9782086717545400625 = (12492679892786105123 : Int) * 9782086717545400625 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 7) = q11EdgeS001G013082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P07LogArgument_exact : q11EdgeS001G013082P07U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P07LogArgument := by
  have hBridge1 : q11EdgeS001G013082P07U = N3.frac (12492679892786105123) (9782086717545400625) := rfl
  have hInt2 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12492679892786105123 : Int) * (12492679892786105123 : Int) * (95689220549578150507809458091750390625 : Int) = (156067050903622250990818534696406845129 : Int) * 9782086717545400625 * 9782086717545400625 := rfl
  have hBridge6 : (q11EdgeS001G013082P07U * q11EdgeS001G013082P07U) = N3.frac (156067050903622250990818534696406845129) (95689220549578150507809458091750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07U ^ 2) = (q11EdgeS001G013082P07U * q11EdgeS001G013082P07U) := pow_two q11EdgeS001G013082P07U
  have hBridge8 : (q11EdgeS001G013082P07U ^ 2) = N3.frac (156067050903622250990818534696406845129) (95689220549578150507809458091750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((156067050903622250990818534696406845129 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 95689220549578150507809458091750390625) * (95689220549578150507809458091750390625 : Int) = (156910086967878456240452323758906845129 : Int) * 95689220549578150507809458091750390625 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P07U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (156910086967878456240452323758906845129) (95689220549578150507809458091750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P07LogArgument = N3.frac (156910086967878456240452323758906845129) (95689220549578150507809458091750390625) := rfl
  have hInt23 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156910086967878456240452323758906845129 : Int) * 95689220549578150507809458091750390625 = (156910086967878456240452323758906845129 : Int) * 95689220549578150507809458091750390625 := rfl
  have hBridge26 : ((q11EdgeS001G013082P07U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P07AtanArgument_exact : q11EdgeS001G013082P07U / q11EdgeS001G013082Y = q11EdgeS001G013082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P07U = N3.frac (12492679892786105123) (9782086717545400625) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918169953906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12492679892786105123 : Int) * 15651338748072641 * (918169953906250000 : Int) = (12492679892786105123 : Int) * 9782086717545400625 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P07U / q11EdgeS001G013082Y) = N3.frac (12492679892786105123) (918169953906250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P07AtanArgument = N3.frac (12492679892786105123) (918169953906250000) := rfl
  have hInt10 : (918169953906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (918169953906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12492679892786105123 : Int) * 918169953906250000 = (12492679892786105123 : Int) * 918169953906250000 := rfl
  have hBridge13 : (q11EdgeS001G013082P07U / q11EdgeS001G013082Y) = q11EdgeS001G013082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P07LogK : Int := 1
def q11EdgeS001G013082P07LogDown : Rat := ((225370820435 : Rat) / 274877906944)
def q11EdgeS001G013082P07LogUp : Rat := ((901483281741 : Rat) / 1099511627776)
def q11EdgeS001G013082P07LogY : Rat := ((-49507086509 : Rat) / 500248727379)
theorem q11EdgeS001G013082P07LogK_exact : logRed q11EdgeS001G013082P07LogArgument = q11EdgeS001G013082P07LogK := by
  have hBridge1 : q11EdgeS001G013082P07LogArgument = N3.frac (156910086967878456240452323758906845129) (95689220549578150507809458091750390625) := rfl
  have hInt2 : (95689220549578150507809458091750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10685348080861125742063938318159971594 : Int) * 156910086967878456240452323758906845129 + (-17521711296428403441023956512726510201 : Int) * 95689220549578150507809458091750390625 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P07LogArgument.num = (156910086967878456240452323758906845129 : Int) ∧ q11EdgeS001G013082P07LogArgument.den = (95689220549578150507809458091750390625 : Nat) := N3.canonical hInt2 (10685348080861125742063938318159971594) (-17521711296428403441023956512726510201) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 156910086967878456240452323758906845129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (156910086967878456240452323758906845129 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 156910086967878456240452323758906845129 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 95689220549578150507809458091750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (95689220549578150507809458091750390625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 95689220549578150507809458091750390625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156910086967878456240452323758906845129 : Int) * 1 * (95689220549578150507809458091750390625 : Int) = (156910086967878456240452323758906845129 : Int) * 95689220549578150507809458091750390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P07LogArgument / pow2z (0 : Int)) = N3.frac (156910086967878456240452323758906845129) (95689220549578150507809458091750390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (95689220549578150507809458091750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95689220549578150507809458091750390624 rfl
  have hInt41 : (4 : Int) * 95689220549578150507809458091750390625 < (156910086967878456240452323758906845129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87973378705322766690119138909718972886 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 156910086967878456240452323758906845129 : Int) - (Nat.log2 95689220549578150507809458091750390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G013082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G013082P07LogDown_exact : rdn (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK) = q11EdgeS001G013082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogArgument = N3.frac (156910086967878456240452323758906845129) (95689220549578150507809458091750390625) := rfl
  have hInt10 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (191378441099156301015618916183500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156910086967878456240452323758906845129 : Int) * 1 * (191378441099156301015618916183500781250 : Int) = (156910086967878456240452323758906845129 : Int) * 95689220549578150507809458091750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK) = N3.frac (156910086967878456240452323758906845129) (191378441099156301015618916183500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (191378441099156301015618916183500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901483281740 : Int) * 191378441099156301015618916183500781250 ≤ (156910086967878456240452323758906845129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173050661502284196353143943031667328104 rfl
  have hInt18 : (156910086967878456240452323758906845129 : Int) * 1099511627776 < ((901483281740 : Int)+1) * 191378441099156301015618916183500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18327779596872104662474973151833453145 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK)) = N3.frac (901483281740) 1099511627776 := root129_rdn_cert (901483281740 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P07LogDown = N3.frac (225370820435) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901483281740 : Int) * 274877906944 = (225370820435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK)) = q11EdgeS001G013082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P07LogUp_exact : rup (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK) = q11EdgeS001G013082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogArgument = N3.frac (156910086967878456240452323758906845129) (95689220549578150507809458091750390625) := rfl
  have hInt10 : (95689220549578150507809458091750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (191378441099156301015618916183500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156910086967878456240452323758906845129 : Int) * 1 * (191378441099156301015618916183500781250 : Int) = (156910086967878456240452323758906845129 : Int) * 95689220549578150507809458091750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK) = N3.frac (156910086967878456240452323758906845129) (191378441099156301015618916183500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (191378441099156301015618916183500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901483281741 : Int)-1) * 191378441099156301015618916183500781250 < (156910086967878456240452323758906845129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173050661502284196353143943031667328103 rfl
  have hInt18 : (156910086967878456240452323758906845129 : Int) * 1099511627776 ≤ (901483281741 : Int) * 191378441099156301015618916183500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18327779596872104662474973151833453146 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK)) = N3.frac (901483281741) 1099511627776 := root129_rup_cert (901483281741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P07LogUp = N3.frac (901483281741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901483281741 : Int) * 1099511627776 = (901483281741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P07LogArgument / pow2z q11EdgeS001G013082P07LogK)) = q11EdgeS001G013082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P07LogY_exact : logCoordinate q11EdgeS001G013082P07LogDown = q11EdgeS001G013082P07LogY := by
  have hBridge1 : q11EdgeS001G013082P07LogDown = N3.frac (225370820435) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225370820435 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49507086509 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P07LogDown - (1 : Rat)) = N3.frac (-49507086509) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225370820435 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500248727379 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P07LogDown + (1 : Rat)) = N3.frac (500248727379) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49507086509 : Int) * 274877906944 * (500248727379 : Int) = (-49507086509 : Int) * 274877906944 * (500248727379 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P07LogDown - (1 : Rat)) / (q11EdgeS001G013082P07LogDown + (1 : Rat))) = N3.frac (-49507086509) (500248727379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P07LogDown = ((q11EdgeS001G013082P07LogDown - (1 : Rat)) / (q11EdgeS001G013082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P07LogDown = N3.frac (-49507086509) (500248727379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt23 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49507086509 : Int) * 500248727379 = (-49507086509 : Int) * 500248727379 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P07LogDown = q11EdgeS001G013082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P07LogH0 : Rat := ((379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372 : Rat) / 377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385)
def q11EdgeS001G013082P07LogH1 : Rat := ((506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827 : Rat) / 1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985)
def q11EdgeS001G013082P07LogH2 : Rat := ((1215227216130721479592682150302410857867757707623858561033074836823839072 : Rat) / 6033602351997640968937215694117037875093128433896939110064484176293262585)
def q11EdgeS001G013082P07LogH3 : Rat := ((694158601947615302711112541876125277476987313831 : Rat) / 4822083151904681430464521717545613654231795863837)
def q11EdgeS001G013082P07LogH4 : Rat := ((308310582913209577174420 : Rat) / 2752736681687399706306051)
def q11EdgeS001G013082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P07LogP1 : Rat := ((2450951614609609807081 : Rat) / 250248789244309064209641)
def q11EdgeS001G013082P07LogP2 : Rat := ((6007163817157453277522435274357334037740561 : Rat) / 62624456518242615980058723604488489015997348881)
def q11EdgeS001G013082P07LogP3 : Rat := ((14723267856886486978354521307208363593787648605219952164338712441 : Rat) / 15671694420773093425810949854849449026215918010121919766401257600761721)
def q11EdgeS001G013082P07LogP4 : Rat := ((36086017126165704752226456706290246941404072187307282898497514268425400673097944594721 : Rat) / 3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161)
def q11EdgeS001G013082P07LogP5 : Rat := ((88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401 : Rat) / 981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201)
def q11EdgeS001G013082P07LogP6 : Rat := ((216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481 : Rat) / 245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841)
theorem q11EdgeS001G013082P07LogH6_exact : hsum (q11EdgeS001G013082P07LogY ^ 2) 6 0 = q11EdgeS001G013082P07LogH6 := by
  have hBridge1 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt2 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge6 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge8 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P07LogH5_exact : hsum (q11EdgeS001G013082P07LogY ^ 2) 5 1 = q11EdgeS001G013082P07LogH5 := by
  have hBridge1 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt2 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge6 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge8 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2450951614609609807081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250248789244309064209641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH6)) = q11EdgeS001G013082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 5 0 q11EdgeS001G013082P07LogH6 q11EdgeS001G013082P07LogH5 q11EdgeS001G013082P07LogH6_exact hBridge32
theorem q11EdgeS001G013082P07LogH4_exact : hsum (q11EdgeS001G013082P07LogY ^ 2) 4 2 = q11EdgeS001G013082P07LogH4 := by
  have hBridge1 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt2 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge6 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge8 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogH4 = N3.frac (308310582913209577174420) (2752736681687399706306051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2752736681687399706306051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2450951614609609807081 : Int) * (1 : Int) * (2752736681687399706306051 : Int) = (2450951614609609807081 : Int) * 250248789244309064209641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH5) = N3.frac (2450951614609609807081) (2752736681687399706306051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2752736681687399706306051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2752736681687399706306051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2752736681687399706306051 + (2450951614609609807081 : Int) * 9) * (2752736681687399706306051 : Int) = (308310582913209577174420 : Int) * 9 * 2752736681687399706306051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH5)) = N3.frac (308310582913209577174420) (2752736681687399706306051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2752736681687399706306051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2752736681687399706306051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308310582913209577174420 : Int) * 2752736681687399706306051 = (308310582913209577174420 : Int) * 2752736681687399706306051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH5)) = q11EdgeS001G013082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 4 1 q11EdgeS001G013082P07LogH5 q11EdgeS001G013082P07LogH4 q11EdgeS001G013082P07LogH5_exact hBridge32
theorem q11EdgeS001G013082P07LogH3_exact : hsum (q11EdgeS001G013082P07LogY ^ 2) 3 3 = q11EdgeS001G013082P07LogH3 := by
  have hBridge1 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt2 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge6 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge8 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogH3 = N3.frac (694158601947615302711112541876125277476987313831) (4822083151904681430464521717545613654231795863837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P07LogH4 = N3.frac (308310582913209577174420) (2752736681687399706306051) := rfl
  have hInt19 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2752736681687399706306051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688869021700668775780645959649373379175970837691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2450951614609609807081 : Int) * (308310582913209577174420 : Int) * (688869021700668775780645959649373379175970837691 : Int) = (755654320992360990066654603821699757288068020 : Int) * 250248789244309064209641 * 2752736681687399706306051 := rfl
  have hBridge23 : ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH4) = N3.frac (755654320992360990066654603821699757288068020) (688869021700668775780645959649373379175970837691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688869021700668775780645959649373379175970837691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4822083151904681430464521717545613654231795863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 688869021700668775780645959649373379175970837691 + (755654320992360990066654603821699757288068020 : Int) * 7) * (4822083151904681430464521717545613654231795863837 : Int) = (694158601947615302711112541876125277476987313831 : Int) * 7 * 688869021700668775780645959649373379175970837691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH4)) = N3.frac (694158601947615302711112541876125277476987313831) (4822083151904681430464521717545613654231795863837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4822083151904681430464521717545613654231795863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4822083151904681430464521717545613654231795863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (694158601947615302711112541876125277476987313831 : Int) * 4822083151904681430464521717545613654231795863837 = (694158601947615302711112541876125277476987313831 : Int) * 4822083151904681430464521717545613654231795863837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH4)) = q11EdgeS001G013082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 3 2 q11EdgeS001G013082P07LogH4 q11EdgeS001G013082P07LogH3 q11EdgeS001G013082P07LogH4_exact hBridge32
theorem q11EdgeS001G013082P07LogH2_exact : hsum (q11EdgeS001G013082P07LogY ^ 2) 2 4 = q11EdgeS001G013082P07LogH2 := by
  have hBridge1 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt2 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge6 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge8 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogH2 = N3.frac (1215227216130721479592682150302410857867757707623858561033074836823839072) (6033602351997640968937215694117037875093128433896939110064484176293262585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P07LogH3 = N3.frac (694158601947615302711112541876125277476987313831) (4822083151904681430464521717545613654231795863837) := rfl
  have hInt19 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4822083151904681430464521717545613654231795863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206720470399528193787443138823407575018625686779387822012896835258652517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2450951614609609807081 : Int) * (694158601947615302711112541876125277476987313831 : Int) * (1206720470399528193787443138823407575018625686779387822012896835258652517 : Int) = (1701349146238657161047802295800656569826404168894147804035600313037311 : Int) * 250248789244309064209641 * 4822083151904681430464521717545613654231795863837 := rfl
  have hBridge23 : ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH3) = N3.frac (1701349146238657161047802295800656569826404168894147804035600313037311) (1206720470399528193787443138823407575018625686779387822012896835258652517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206720470399528193787443138823407575018625686779387822012896835258652517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6033602351997640968937215694117037875093128433896939110064484176293262585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1206720470399528193787443138823407575018625686779387822012896835258652517 + (1701349146238657161047802295800656569826404168894147804035600313037311 : Int) * 5) * (6033602351997640968937215694117037875093128433896939110064484176293262585 : Int) = (1215227216130721479592682150302410857867757707623858561033074836823839072 : Int) * 5 * 1206720470399528193787443138823407575018625686779387822012896835258652517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH3)) = N3.frac (1215227216130721479592682150302410857867757707623858561033074836823839072) (6033602351997640968937215694117037875093128433896939110064484176293262585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6033602351997640968937215694117037875093128433896939110064484176293262585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6033602351997640968937215694117037875093128433896939110064484176293262585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1215227216130721479592682150302410857867757707623858561033074836823839072 : Int) * 6033602351997640968937215694117037875093128433896939110064484176293262585 = (1215227216130721479592682150302410857867757707623858561033074836823839072 : Int) * 6033602351997640968937215694117037875093128433896939110064484176293262585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH3)) = q11EdgeS001G013082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 2 3 q11EdgeS001G013082P07LogH3 q11EdgeS001G013082P07LogH2 q11EdgeS001G013082P07LogH3_exact hBridge32
theorem q11EdgeS001G013082P07LogH1_exact : hsum (q11EdgeS001G013082P07LogY ^ 2) 1 5 = q11EdgeS001G013082P07LogH1 := by
  have hBridge1 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt2 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge6 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge8 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogH1 = N3.frac (506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827) (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P07LogH2 = N3.frac (1215227216130721479592682150302410857867757707623858561033074836823839072) (6033602351997640968937215694117037875093128433896939110064484176293262585) := rfl
  have hInt19 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6033602351997640968937215694117037875093128433896939110064484176293262585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2450951614609609807081 : Int) * (1215227216130721479592682150302410857867757707623858561033074836823839072 : Int) * (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) = (2978463107493133074177182191324522324287310280935599732226363499000378022531078299463710068832 : Int) * 250248789244309064209641 * 6033602351997640968937215694117037875093128433896939110064484176293262585 := rfl
  have hBridge23 : ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH2) = N3.frac (2978463107493133074177182191324522324287310280935599732226363499000378022531078299463710068832) (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 + (2978463107493133074177182191324522324287310280935599732226363499000378022531078299463710068832 : Int) * 3) * (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) = (506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827 : Int) * 3 * 1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH2)) = N3.frac (506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827) (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827 : Int) * 1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 = (506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827 : Int) * 1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH2)) = q11EdgeS001G013082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 1 4 q11EdgeS001G013082P07LogH2 q11EdgeS001G013082P07LogH1 q11EdgeS001G013082P07LogH2_exact hBridge32
theorem q11EdgeS001G013082P07LogH0_exact : hsum (q11EdgeS001G013082P07LogY ^ 2) 0 6 = q11EdgeS001G013082P07LogH0 := by
  have hBridge1 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt2 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge6 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge8 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P07LogH0 = N3.frac (379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372) (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P07LogH1 = N3.frac (506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827) (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985) := rfl
  have hInt19 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2450951614609609807081 : Int) * (506279024230501508995163005687599470282287082897974473328866523993162641849633099582752477262827 : Int) * (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) = (1240865391880725439791443236357533807533282180272925153953077832863284603565733126591181041557097937111944806402677987 : Int) * 250248789244309064209641 * 1509901683369025127762957470488824843873999317851116620789920481482486791481306063849866301581985 := rfl
  have hBridge23 : ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH1) = N3.frac (1240865391880725439791443236357533807533282180272925153953077832863284603565733126591181041557097937111944806402677987) (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 + (1240865391880725439791443236357533807533282180272925153953077832863284603565733126591181041557097937111944806402677987 : Int) * 1) * (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) = (379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372 : Int) * 1 * 377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH1)) = N3.frac (379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372) (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372 : Int) * 377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 = (379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372 : Int) * 377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P07LogY ^ 2) * q11EdgeS001G013082P07LogH1)) = q11EdgeS001G013082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 0 5 q11EdgeS001G013082P07LogH1 q11EdgeS001G013082P07LogH0 q11EdgeS001G013082P07LogH1_exact hBridge32
theorem q11EdgeS001G013082P07LogP0_exact : (q11EdgeS001G013082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P07LogP0 := by
  have hBridge1 : q11EdgeS001G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P07LogP1_exact : (q11EdgeS001G013082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P07LogP1 := by
  have hBridge1 : q11EdgeS001G013082P07LogP1 = N3.frac (2450951614609609807081) (250248789244309064209641) := rfl
  have hBridge2 : q11EdgeS001G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt4 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge8 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge10 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2450951614609609807081 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 1 * 250248789244309064209641 := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogP0 * (q11EdgeS001G013082P07LogY ^ 2)) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2450951614609609807081 : Int) * 250248789244309064209641 = (2450951614609609807081 : Int) * 250248789244309064209641 := rfl
  have hBridge19 : (q11EdgeS001G013082P07LogP0 * (q11EdgeS001G013082P07LogY ^ 2)) = q11EdgeS001G013082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 0 q11EdgeS001G013082P07LogP0 q11EdgeS001G013082P07LogP1 q11EdgeS001G013082P07LogP0_exact hBridge19
theorem q11EdgeS001G013082P07LogP2_exact : (q11EdgeS001G013082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P07LogP2 := by
  have hBridge1 : q11EdgeS001G013082P07LogP2 = N3.frac (6007163817157453277522435274357334037740561) (62624456518242615980058723604488489015997348881) := rfl
  have hBridge2 : q11EdgeS001G013082P07LogP1 = N3.frac (2450951614609609807081) (250248789244309064209641) := rfl
  have hBridge3 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt4 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge8 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge10 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge9.trans hBridge8
  have hInt11 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62624456518242615980058723604488489015997348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2450951614609609807081 : Int) * (2450951614609609807081 : Int) * (62624456518242615980058723604488489015997348881 : Int) = (6007163817157453277522435274357334037740561 : Int) * 250248789244309064209641 * 250248789244309064209641 := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogP1 * (q11EdgeS001G013082P07LogY ^ 2)) = N3.frac (6007163817157453277522435274357334037740561) (62624456518242615980058723604488489015997348881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62624456518242615980058723604488489015997348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62624456518242615980058723604488489015997348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6007163817157453277522435274357334037740561 : Int) * 62624456518242615980058723604488489015997348881 = (6007163817157453277522435274357334037740561 : Int) * 62624456518242615980058723604488489015997348881 := rfl
  have hBridge19 : (q11EdgeS001G013082P07LogP1 * (q11EdgeS001G013082P07LogY ^ 2)) = q11EdgeS001G013082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 1 q11EdgeS001G013082P07LogP1 q11EdgeS001G013082P07LogP2 q11EdgeS001G013082P07LogP1_exact hBridge19
theorem q11EdgeS001G013082P07LogP3_exact : (q11EdgeS001G013082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P07LogP3 := by
  have hBridge1 : q11EdgeS001G013082P07LogP3 = N3.frac (14723267856886486978354521307208363593787648605219952164338712441) (15671694420773093425810949854849449026215918010121919766401257600761721) := rfl
  have hBridge2 : q11EdgeS001G013082P07LogP2 = N3.frac (6007163817157453277522435274357334037740561) (62624456518242615980058723604488489015997348881) := rfl
  have hBridge3 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt4 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge8 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge10 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge9.trans hBridge8
  have hInt11 : (62624456518242615980058723604488489015997348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15671694420773093425810949854849449026215918010121919766401257600761721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6007163817157453277522435274357334037740561 : Int) * (2450951614609609807081 : Int) * (15671694420773093425810949854849449026215918010121919766401257600761721 : Int) = (14723267856886486978354521307208363593787648605219952164338712441 : Int) * 62624456518242615980058723604488489015997348881 * 250248789244309064209641 := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogP2 * (q11EdgeS001G013082P07LogY ^ 2)) = N3.frac (14723267856886486978354521307208363593787648605219952164338712441) (15671694420773093425810949854849449026215918010121919766401257600761721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15671694420773093425810949854849449026215918010121919766401257600761721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15671694420773093425810949854849449026215918010121919766401257600761721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14723267856886486978354521307208363593787648605219952164338712441 : Int) * 15671694420773093425810949854849449026215918010121919766401257600761721 = (14723267856886486978354521307208363593787648605219952164338712441 : Int) * 15671694420773093425810949854849449026215918010121919766401257600761721 := rfl
  have hBridge19 : (q11EdgeS001G013082P07LogP2 * (q11EdgeS001G013082P07LogY ^ 2)) = q11EdgeS001G013082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 2 q11EdgeS001G013082P07LogP2 q11EdgeS001G013082P07LogP3 q11EdgeS001G013082P07LogP2_exact hBridge19
theorem q11EdgeS001G013082P07LogP4_exact : (q11EdgeS001G013082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P07LogP4 := by
  have hBridge1 : q11EdgeS001G013082P07LogP4 = N3.frac (36086017126165704752226456706290246941404072187307282898497514268425400673097944594721) (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161) := rfl
  have hBridge2 : q11EdgeS001G013082P07LogP3 = N3.frac (14723267856886486978354521307208363593787648605219952164338712441) (15671694420773093425810949854849449026215918010121919766401257600761721) := rfl
  have hBridge3 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt4 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge8 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge10 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge9.trans hBridge8
  have hInt11 : (15671694420773093425810949854849449026215918010121919766401257600761721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14723267856886486978354521307208363593787648605219952164338712441 : Int) * (2450951614609609807081 : Int) * (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 : Int) = (36086017126165704752226456706290246941404072187307282898497514268425400673097944594721 : Int) * 15671694420773093425810949854849449026215918010121919766401257600761721 * 250248789244309064209641 := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogP3 * (q11EdgeS001G013082P07LogY ^ 2)) = N3.frac (36086017126165704752226456706290246941404072187307282898497514268425400673097944594721) (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36086017126165704752226456706290246941404072187307282898497514268425400673097944594721 : Int) * 3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 = (36086017126165704752226456706290246941404072187307282898497514268425400673097944594721 : Int) * 3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 := rfl
  have hBridge19 : (q11EdgeS001G013082P07LogP3 * (q11EdgeS001G013082P07LogY ^ 2)) = q11EdgeS001G013082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 3 q11EdgeS001G013082P07LogP3 q11EdgeS001G013082P07LogP4 q11EdgeS001G013082P07LogP3_exact hBridge19
theorem q11EdgeS001G013082P07LogP5_exact : (q11EdgeS001G013082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P07LogP5 := by
  have hBridge1 : q11EdgeS001G013082P07LogP5 = N3.frac (88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401) (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201) := rfl
  have hBridge2 : q11EdgeS001G013082P07LogP4 = N3.frac (36086017126165704752226456706290246941404072187307282898497514268425400673097944594721) (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161) := rfl
  have hBridge3 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt4 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge8 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge10 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge9.trans hBridge8
  have hInt11 : (3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36086017126165704752226456706290246941404072187307282898497514268425400673097944594721 : Int) * (2450951614609609807081 : Int) * (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 : Int) = (88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401 : Int) * 3921822554205260072111577845425519074997400825587315898155637614240225432418976789220431952161 * 250248789244309064209641 := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogP4 * (q11EdgeS001G013082P07LogY ^ 2)) = N3.frac (88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401) (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401 : Int) * 981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 = (88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401 : Int) * 981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 := rfl
  have hBridge19 : (q11EdgeS001G013082P07LogP4 * (q11EdgeS001G013082P07LogY ^ 2)) = q11EdgeS001G013082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 4 q11EdgeS001G013082P07LogP4 q11EdgeS001G013082P07LogP5 q11EdgeS001G013082P07LogP4_exact hBridge19
theorem q11EdgeS001G013082P07LogP6_exact : (q11EdgeS001G013082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P07LogP6 := by
  have hBridge1 : q11EdgeS001G013082P07LogP6 = N3.frac (216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481) (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841) := rfl
  have hBridge2 : q11EdgeS001G013082P07LogP5 = N3.frac (88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401) (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201) := rfl
  have hBridge3 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hInt4 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge8 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge10 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge9.trans hBridge8
  have hInt11 : (981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88445081940205865632520441469026379871438670270794482091399271195804625196258947038481376380699495541019401 : Int) * (2450951614609609807081 : Int) * (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 : Int) = (216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481 : Int) * 981431345820889988690126182877262351971088272770438059807490150314139213613318853751731925175111916006107262186984201 * 250248789244309064209641 := rfl
  have hBridge15 : (q11EdgeS001G013082P07LogP5 * (q11EdgeS001G013082P07LogY ^ 2)) = N3.frac (216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481) (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481 : Int) * 245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 = (216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481 : Int) * 245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 := rfl
  have hBridge19 : (q11EdgeS001G013082P07LogP5 * (q11EdgeS001G013082P07LogY ^ 2)) = q11EdgeS001G013082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07LogY ^ 2) 5 q11EdgeS001G013082P07LogP5 q11EdgeS001G013082P07LogP6 q11EdgeS001G013082P07LogP5_exact hBridge19
def q11EdgeS001G013082P07LogPositive : QI := ⟨((543782488979 : Rat) / 1099511627776), ((543782488981 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P07LogPositive_exact : logPos q11EdgeS001G013082P07LogArgument q11EdgeS001G013082P07LogK = q11EdgeS001G013082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P07LogArgument q11EdgeS001G013082P07LogK q11EdgeS001G013082P07LogDown q11EdgeS001G013082P07LogUp q11EdgeS001G013082P07LogY q11EdgeS001G013082P07LogH0 q11EdgeS001G013082P07LogP6 q11EdgeS001G013082P07LogPositive
    q11EdgeS001G013082P07LogDown_exact q11EdgeS001G013082P07LogUp_exact q11EdgeS001G013082P07LogY_exact q11EdgeS001G013082P07LogH0_exact q11EdgeS001G013082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P07LogDown = N3.frac (225370820435) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G013082P07LogUp = N3.frac (901483281741) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P07LogY = N3.frac (-49507086509) (500248727379) := rfl
  have hBridge7 : q11EdgeS001G013082P07LogH0 = N3.frac (379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372) (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385) := rfl
  have hBridge8 : q11EdgeS001G013082P07LogP6 = N3.frac (216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481) (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225370820435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225370820434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500248727379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500248727378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49507086509 : Int) * 1 < (0 : Int) * 500248727379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49507086508 rfl
  have hBridge16 : q11EdgeS001G013082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082P07LogY) = N3.frac (49507086509) (500248727379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49507086509) (500248727379))
  have hInt18 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49507086509 : Int) * (379091933532923371085490023644103539316402267196891578179836785703806881844693491821007972233975185599463240748391595372 : Int) * (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 : Int) = (-18767737148278515331997263835205089348690209764760244296842716509338861750114782202171925624966079502431957683696116614690128036348 : Int) * 500248727379 * 377851068141042645645698580407746005508868985016618653025883707870943597241127758694416791192418087662351295941988917385 := rfl
  have hBridge22 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0) = N3.frac (-18767737148278515331997263835205089348690209764760244296842716509338861750114782202171925624966079502431957683696116614690128036348) (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18767737148278515331997263835205089348690209764760244296842716509338861750114782202171925624966079502431957683696116614690128036348 : Int) * (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 : Int) = (-37535474296557030663994527670410178697380419529520488593685433018677723500229564404343851249932159004863915367392233229380256072696 : Int) * 1 * 189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) = N3.frac (-37535474296557030663994527670410178697380419529520488593685433018677723500229564404343851249932159004863915367392233229380256072696) (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122862090952279274005427226969707708184867480481629536567633176042983131291107402790566412098458125170750856010641001917861362234904453832050463422624739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49507086509 : Int) * (216774616385626807203125241832168131118201845072545102309911333512118275276454390748365378016265735183896873574858070765688178481 : Int) * (122862090952279274005427226969707708184867480481629536567633176042983131291107402790566412098458125170750856010641001917861362234904453832050463422624739 : Int) = (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829 : Int) * 500248727379 * 245602006018090504255437967075319951115680138469971087177827309098952651892714057267811466902458662757814519786732608554323624681239418881841 := rfl
  have hBridge32 : ((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) = N3.frac (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829) (122862090952279274005427226969707708184867480481629536567633176042983131291107402790566412098458125170750856010641001917861362234904453832050463422624739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500248727379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49507086509 : Int) * (-49507086509 : Int) * (250248789244309064209641 : Int) = (2450951614609609807081 : Int) * 500248727379 * 500248727379 := rfl
  have hBridge37 : (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) = N3.frac (2450951614609609807081) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082P07LogY ^ 2) = (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogY) := pow_two q11EdgeS001G013082P07LogY
  have hBridge39 : (q11EdgeS001G013082P07LogY ^ 2) = N3.frac (2450951614609609807081) (250248789244309064209641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250248789244309064209641 - (2450951614609609807081 : Int) * 1) * (250248789244309064209641 : Int) = (247797837629699454402560 : Int) * 1 * 250248789244309064209641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2)) = N3.frac (247797837629699454402560) (250248789244309064209641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (122862090952279274005427226969707708184867480481629536567633176042983131291107402790566412098458125170750856010641001917861362234904453832050463422624739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250248789244309064209641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121658772282474162736739886289792719166375595097424901328321400176102584540692890816898957522421091717138491392843164760327445842450360107511830533898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247797837629699454402560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829 : Int) * 250248789244309064209641 * (121658772282474162736739886289792719166375595097424901328321400176102584540692890816898957522421091717138491392843164760327445842450360107511830533898240 : Int) = (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829 : Int) * 122862090952279274005427226969707708184867480481629536567633176042983131291107402790566412098458125170750856010641001917861362234904453832050463422624739 * (247797837629699454402560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))) = N3.frac (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829) (121658772282474162736739886289792719166375595097424901328321400176102584540692890816898957522421091717138491392843164760327445842450360107511830533898240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121658772282474162736739886289792719166375595097424901328321400176102584540692890816898957522421091717138491392843164760327445842450360107511830533898240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829 : Int) * (60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 : Int) = (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829 : Int) * 1 * 121658772282474162736739886289792719166375595097424901328321400176102584540692890816898957522421091717138491392843164760327445842450360107511830533898240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2)))) = N3.frac (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829) (60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G013082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G013082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G013082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901483281741 : Int) * 274877906944 - (225370820435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G013082P07LogUp - q11EdgeS001G013082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901483281740 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225370820435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (901483281740 : Int) = (1 : Int) * 1099511627776 * (225370820435 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082P07LogUp - q11EdgeS001G013082P07LogDown) / q11EdgeS001G013082P07LogDown) = N3.frac (1) (901483281740) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4683862732875255265364485622157019687905460411250858701140373906779949504816676296450609864613212031109831918624461843272606664934338864139205475555082240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37535474296557030663994527670410178697380419529520488593685433018677723500229564404343851249932159004863915367392233229380256072696 : Int) * 60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 - (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829 : Int) * 189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915) * (4683862732875255265364485622157019687905460411250858701140373906779949504816676296450609864613212031109831918624461843272606664934338864139205475555082240 : Int) = (-930120936510025997832229061510616481211272502021218995385524042293329638913945134140057219993695780989274917997941538899579869763853617648932406700238009 : Int) * 189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 * 60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) = N3.frac (-930120936510025997832229061510616481211272502021218995385524042293329638913945134140057219993695780989274917997941538899579869763853617648932406700238009) (4683862732875255265364485622157019687905460411250858701140373906779949504816676296450609864613212031109831918624461843272606664934338864139205475555082240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4683862732875255265364485622157019687905460411250858701140373906779949504816676296450609864613212031109831918624461843272606664934338864139205475555082240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (446687958991551901375244676795675247946306267857633466829335585287089300614993695874272333585091784583075706350752052619228998654779325879974887424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-930120936510025997832229061510616481211272502021218995385524042293329638913945134140057219993695780989274917997941538899579869763853617648932406700238009 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4683862732875255265364485622157019687905460411250858701140373906779949504816676296450609864613212031109831918624461843272606664934338864139205475555082240) * (446687958991551901375244676795675247946306267857633466829335585287089300614993695874272333585091784583075706350752052619228998654779325879974887424000000000000000000000 : Int) = (220917254534936661564055046774429567112602007745908526278504854083420623672018279774068523180074719297006114621793320690867086710069479949031430758484069413596568556183 : Int) * 4683862732875255265364485622157019687905460411250858701140373906779949504816676296450609864613212031109831918624461843272606664934338864139205475555082240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) + ((q11EdgeS001G013082P07LogK : Rat) * L2.lo)) = N3.frac (220917254534936661564055046774429567112602007745908526278504854083420623672018279774068523180074719297006114621793320690867086710069479949031430758484069413596568556183) (446687958991551901375244676795675247946306267857633466829335585287089300614993695874272333585091784583075706350752052619228998654779325879974887424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37535474296557030663994527670410178697380419529520488593685433018677723500229564404343851249932159004863915367392233229380256072696 : Int) * 60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 + (10731879686358515248394585682546693326301673648529905760861036116303990253951303413572214019791754560881667543805134596793768520977499212829 : Int) * 189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915) * (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 : Int) = (-310040312169457762786843283387454571672053437082989512547883478935385679784011439880316239756001886676742329265188587365944626345315792432233957273820781 : Int) * 189019515976352394762427970574401842169682433052206900341951492409289340091762496685632602346615924266792096845811362931968218583915 * 60829386141237081368369943144896359583187797548712450664160700088051292270346445408449478761210545858569245696421582380163722921225180053755915266949120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) = N3.frac (-310040312169457762786843283387454571672053437082989512547883478935385679784011439880316239756001886676742329265188587365944626345315792432233957273820781) (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901483281740 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-310040312169457762786843283387454571672053437082989512547883478935385679784011439880316239756001886676742329265188587365944626345315792432233957273820781 : Int) * 901483281740 + (1 : Int) * 1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080) * (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 : Int) = (-310040312167725853156071692891719297382618330422976841118198277660518025647016687960752417756505139113755474329724726385072040620776080065878129312980589 : Int) * 1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 * 901483281740 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) + ((q11EdgeS001G013082P07LogUp - q11EdgeS001G013082P07LogDown) / q11EdgeS001G013082P07LogDown)) = N3.frac (-310040312167725853156071692891719297382618330422976841118198277660518025647016687960752417756505139113755474329724726385072040620776080065878129312980589) (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (148895986330517300458414892265225082648768755952544488943111861762363100204997898624757444528363928194358568783584017539742999551593108626658295808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-310040312167725853156071692891719297382618330422976841118198277660518025647016687960752417756505139113755474329724726385072040620776080065878129312980589 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080) * (148895986330517300458414892265225082648768755952544488943111861762363100204997898624757444528363928194358568783584017539742999551593108626658295808000000000000000000000 : Int) = (73639084845196593180675623983821119371268578374105557766880344660339198416046709743764135800987794512438263617515440055304846539851124743300324783843755612642083491619 : Int) * 1561287577625085088454828540719006562635153470416952900380124635593316501605558765483536621537737343703277306208153947757535554978112954713068491851694080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) + ((q11EdgeS001G013082P07LogUp - q11EdgeS001G013082P07LogDown) / q11EdgeS001G013082P07LogDown)) + ((q11EdgeS001G013082P07LogK : Rat) * L2.hi)) = N3.frac (73639084845196593180675623983821119371268578374105557766880344660339198416046709743764135800987794512438263617515440055304846539851124743300324783843755612642083491619) (148895986330517300458414892265225082648768755952544488943111861762363100204997898624757444528363928194358568783584017539742999551593108626658295808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (446687958991551901375244676795675247946306267857633466829335585287089300614993695874272333585091784583075706350752052619228998654779325879974887424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543782488979 : Int) * 446687958991551901375244676795675247946306267857633466829335585287089300614993695874272333585091784583075706350752052619228998654779325879974887424000000000000000000000 ≤ (220917254534936661564055046774429567112602007745908526278504854083420623672018279774068523180074719297006114621793320690867086710069479949031430758484069413596568556183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137550853662895167148179078614689334497451715331403652510018265048309788707486428508557674807664092632740275282130360981685867812848250409007783012136879776748439339008 rfl
  have hInt115 : (220917254534936661564055046774429567112602007745908526278504854083420623672018279774068523180074719297006114621793320690867086710069479949031430758484069413596568556183 : Int) * 1099511627776 < ((543782488979 : Int)+1) * 446687958991551901375244676795675247946306267857633466829335585287089300614993695874272333585091784583075706350752052619228998654779325879974887424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309137105328656734227065598180985913448854552526229814319317320238779511907507267365714658777427691950335431068621691637543130841931075470967104411863120223251560660991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) + ((q11EdgeS001G013082P07LogK : Rat) * L2.lo))) = N3.frac (543782488979) 1099511627776 := root129_rdn_cert (543782488979 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (148895986330517300458414892265225082648768755952544488943111861762363100204997898624757444528363928194358568783584017539742999551593108626658295808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543782488981 : Int)-1) * 148895986330517300458414892265225082648768755952544488943111861762363100204997898624757444528363928194358568783584017539742999551593108626658295808000000000000000000000 < (73639084845196593180675623983821119371268578374105557766880344660339198416046709743764135800987794512438263617515440055304846539851124743300324783843755612642083491619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136324568586971492413019105636235049861400346643549483209965962743653159374782585535988452300895781073551737311758917237266885990812579074182883869233343950104343609343 rfl
  have hInt119 : (73639084845196593180675623983821119371268578374105557766880344660339198416046709743764135800987794512438263617515440055304846539851124743300324783843755612642083491619 : Int) * 1099511627776 ≤ (543782488981 : Int) * 148895986330517300458414892265225082648768755952544488943111861762363100204997898624757444528363928194358568783584017539742999551593108626658295808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12571417743545808045395786628990032787368409308995005733145899018709940830215313088768992227468147120806831471825100302476113560780529552475411938766656049895656390656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) + ((q11EdgeS001G013082P07LogUp - q11EdgeS001G013082P07LogDown) / q11EdgeS001G013082P07LogDown)) + ((q11EdgeS001G013082P07LogK : Rat) * L2.hi))) = N3.frac (543782488981) 1099511627776 := root129_rup_cert (543782488981 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082P07LogPositive.lo = N3.frac (543782488979) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G013082P07LogPositive.hi = N3.frac (543782488981) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543782488979 : Int) * 1099511627776 = (543782488979 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) + ((q11EdgeS001G013082P07LogK : Rat) * L2.lo))) = q11EdgeS001G013082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543782488981 : Int) * 1099511627776 = (543782488981 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082P07LogY * q11EdgeS001G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P07LogY) * q11EdgeS001G013082P07LogP6) / ((1 : Rat) - (q11EdgeS001G013082P07LogY ^ 2))))) + ((q11EdgeS001G013082P07LogUp - q11EdgeS001G013082P07LogDown) / q11EdgeS001G013082P07LogDown)) + ((q11EdgeS001G013082P07LogK : Rat) * L2.hi))) = q11EdgeS001G013082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082P07LogValue : QI := ⟨((543782488979 : Rat) / 1099511627776), ((543782488981 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P07LogValue_exact : logI q11EdgeS001G013082P07LogArgument = q11EdgeS001G013082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P07LogArgument q11EdgeS001G013082P07LogK q11EdgeS001G013082P07LogPositive q11EdgeS001G013082P07LogValue q11EdgeS001G013082P07LogK_exact q11EdgeS001G013082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P07LogArgument = N3.frac (156910086967878456240452323758906845129) (95689220549578150507809458091750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (95689220549578150507809458091750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95689220549578150507809458091750390624 rfl
  have hInt7 : (0 : Int) * 95689220549578150507809458091750390625 < (156910086967878456240452323758906845129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156910086967878456240452323758906845128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P07LogPositive.lo = N3.frac (543782488979) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082P07LogPositive.hi = N3.frac (543782488981) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082P07LogValue.lo = N3.frac (543782488979) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082P07LogValue.hi = N3.frac (543782488981) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543782488979 : Int) * 1099511627776 = (543782488979 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082P07LogPositive.lo = q11EdgeS001G013082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543782488981 : Int) * 1099511627776 = (543782488981 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082P07LogPositive.hi = q11EdgeS001G013082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P07AtanMagnitude : Rat := ((12492679892786105123 : Rat) / 918169953906250000)
def q11EdgeS001G013082P07AtanReduced : Rat := ((918169953906250000 : Rat) / 12492679892786105123)
def q11EdgeS001G013082P07AtanRatio : Rat := ((918169953906250000 : Rat) / 12492679892786105123)
def q11EdgeS001G013082P07AtanDown : Rat := ((40405203257 : Rat) / 549755813888)
def q11EdgeS001G013082P07AtanUp : Rat := ((80810406515 : Rat) / 1099511627776)
def q11EdgeS001G013082P07AtanIndex : Nat := 0
theorem q11EdgeS001G013082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P07AtanArgument = q11EdgeS001G013082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P07AtanArgument = N3.frac (12492679892786105123) (918169953906250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (918169953906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918169953906249999 rfl
  have hInt5 : (0 : Int) * 918169953906250000 ≤ (12492679892786105123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12492679892786105123 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P07AtanMagnitude = N3.frac (12492679892786105123) (918169953906250000) := rfl
  have hInt8 : (918169953906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (918169953906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12492679892786105123 : Int) * 918169953906250000 = (12492679892786105123 : Int) * 918169953906250000 := rfl
  have hBridge11 : q11EdgeS001G013082P07AtanArgument = q11EdgeS001G013082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P07AtanMagnitude = q11EdgeS001G013082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P07AtanMagnitude = N3.frac (12492679892786105123) (918169953906250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (918169953906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918169953906249999 rfl
  have hInt5 : (1 : Int) * 918169953906250000 < (12492679892786105123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11574509938879855122 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (918169953906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 918169953906250000 * (12492679892786105123 : Int) = (918169953906250000 : Int) * 1 * (12492679892786105123 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P07AtanMagnitude) = N3.frac (918169953906250000) (12492679892786105123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P07AtanReduced = N3.frac (918169953906250000) (12492679892786105123) := rfl
  have hInt14 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (918169953906250000 : Int) * 12492679892786105123 = (918169953906250000 : Int) * 12492679892786105123 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P07AtanMagnitude) = q11EdgeS001G013082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P07AtanIndex_exact : atIdx q11EdgeS001G013082P07AtanReduced = q11EdgeS001G013082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P07AtanReduced = N3.frac (918169953906250000) (12492679892786105123) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12492679892786105123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12492679892786105122 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (918169953906250000 : Int) * 8 < (1 : Int) * 12492679892786105123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5147320261536105122 rfl
  have hBridge13 : q11EdgeS001G013082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P07AtanIndex]
theorem q11EdgeS001G013082P07AtanRatio_exact : (q11EdgeS001G013082P07AtanReduced - (q11EdgeS001G013082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P07AtanReduced * ((q11EdgeS001G013082P07AtanIndex : Rat) / 4)) = q11EdgeS001G013082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P07AtanReduced = N3.frac (918169953906250000) (12492679892786105123) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((918169953906250000 : Int) * 1 - (0 : Int) * 12492679892786105123) * (12492679892786105123 : Int) = (918169953906250000 : Int) * 12492679892786105123 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P07AtanReduced - ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (918169953906250000) (12492679892786105123) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (918169953906250000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12492679892786105123 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P07AtanReduced * ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P07AtanReduced * ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (918169953906250000 : Int) * 1 * (12492679892786105123 : Int) = (918169953906250000 : Int) * 12492679892786105123 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P07AtanReduced - ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P07AtanReduced * ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (918169953906250000) (12492679892786105123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P07AtanRatio = N3.frac (918169953906250000) (12492679892786105123) := rfl
  have hInt35 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12492679892786105123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (918169953906250000 : Int) * 12492679892786105123 = (918169953906250000 : Int) * 12492679892786105123 := rfl
  have hBridge38 : ((q11EdgeS001G013082P07AtanReduced - ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P07AtanReduced * ((q11EdgeS001G013082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P07AtanDown_exact : rdn q11EdgeS001G013082P07AtanRatio = q11EdgeS001G013082P07AtanDown := by
  have hBridge1 : q11EdgeS001G013082P07AtanRatio = N3.frac (918169953906250000) (12492679892786105123) := rfl
  have hInt2 : 0 < (12492679892786105123 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80810406514 : Int) * 12492679892786105123 ≤ (918169953906250000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9156736159632028778 rfl
  have hInt4 : (918169953906250000 : Int) * 1099511627776 < ((80810406514 : Int)+1) * 12492679892786105123 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3335943733154076344 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P07AtanRatio) = N3.frac (80810406514) 1099511627776 := root129_rdn_cert (80810406514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80810406514 : Int) * 549755813888 = (40405203257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P07AtanRatio) = q11EdgeS001G013082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P07AtanUp_exact : rup q11EdgeS001G013082P07AtanRatio = q11EdgeS001G013082P07AtanUp := by
  have hBridge1 : q11EdgeS001G013082P07AtanRatio = N3.frac (918169953906250000) (12492679892786105123) := rfl
  have hInt2 : 0 < (12492679892786105123 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80810406515 : Int)-1) * 12492679892786105123 < (918169953906250000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9156736159632028777 rfl
  have hInt4 : (918169953906250000 : Int) * 1099511627776 ≤ (80810406515 : Int) * 12492679892786105123 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3335943733154076345 rfl
  have hBridge5 : (rup q11EdgeS001G013082P07AtanRatio) = N3.frac (80810406515) 1099511627776 := root129_rup_cert (80810406515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P07AtanUp = N3.frac (80810406515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80810406515 : Int) * 1099511627776 = (80810406515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P07AtanRatio) = q11EdgeS001G013082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P07AtanH0 : Rat := ((8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G013082P07AtanH1 : Rat := ((9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G013082P07AtanH2 : Rat := ((19058132173920965507598134046519543225100939590483625603732224502537186837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G013082P07AtanH3 : Rat := ((9005216174393649252960288537862494321551623848415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G013082P07AtanH4 : Rat := ((3309852779888074879769543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G013082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P07AtanP1 : Rat := ((1632580450239483408049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G013082P07AtanP2 : Rat := ((2665318926504154360217692386830763837986401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G013082P07AtanP3 : Rat := ((4351347573063968912330379374595438658808118208579300597195941649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G013082P07AtanP4 : Rat := ((7103924979981257792081445616258806764809566949237082290594442692991467129134260932801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G013082P07AtanP5 : Rat := ((11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G013082P07AtanP6 : Rat := ((18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G013082P07AtanH6_exact : hsum (-q11EdgeS001G013082P07AtanDown ^ 2) 6 0 = q11EdgeS001G013082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge8 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (-1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P07AtanH5_exact : hsum (-q11EdgeS001G013082P07AtanDown ^ 2) 5 1 = q11EdgeS001G013082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge8 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (-1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1632580450239483408049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH6)) = q11EdgeS001G013082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P07AtanDown ^ 2) 5 0 q11EdgeS001G013082P07AtanH6 q11EdgeS001G013082P07AtanH5 q11EdgeS001G013082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_68e934139f04b2c4 : q11EdgeS001G013082P07AtanH4 = N3.frac (3309852779888074879769543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanH4_exact : hsum (-q11EdgeS001G013082P07AtanDown ^ 2) 4 2 = q11EdgeS001G013082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge8 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (-1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P07AtanH4 = N3.frac (3309852779888074879769543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68e934139f04b2c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1632580450239483408049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1632580450239483408049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH5) = N3.frac (-1632580450239483408049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1632580450239483408049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309852779888074879769543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH5)) = N3.frac (3309852779888074879769543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309852779888074879769543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309852779888074879769543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH5)) = q11EdgeS001G013082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P07AtanDown ^ 2) 4 1 q11EdgeS001G013082P07AtanH5 q11EdgeS001G013082P07AtanH4 q11EdgeS001G013082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9ac2dd6a35dd8c1c : q11EdgeS001G013082P07AtanH3 = N3.frac (9005216174393649252960288537862494321551623848415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanH3_exact : hsum (-q11EdgeS001G013082P07AtanDown ^ 2) 3 3 = q11EdgeS001G013082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge8 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (-1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P07AtanH3 = N3.frac (9005216174393649252960288537862494321551623848415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ac2dd6a35dd8c1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P07AtanH4 = N3.frac (3309852779888074879769543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68e934139f04b2c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1632580450239483408049 : Int) * (3309852779888074879769543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5403600941616079060715909224215266081351251607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH4) = N3.frac (-5403600941616079060715909224215266081351251607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5403600941616079060715909224215266081351251607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9005216174393649252960288537862494321551623848415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH4)) = N3.frac (9005216174393649252960288537862494321551623848415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9005216174393649252960288537862494321551623848415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9005216174393649252960288537862494321551623848415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH4)) = q11EdgeS001G013082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P07AtanDown ^ 2) 3 2 q11EdgeS001G013082P07AtanH4 q11EdgeS001G013082P07AtanH3 q11EdgeS001G013082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c1903d0478ea28f8 : q11EdgeS001G013082P07AtanH2 = N3.frac (19058132173920965507598134046519543225100939590483625603732224502537186837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanH2_exact : hsum (-q11EdgeS001G013082P07AtanDown ^ 2) 2 4 = q11EdgeS001G013082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge8 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (-1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P07AtanH2 = N3.frac (19058132173920965507598134046519543225100939590483625603732224502537186837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c1903d0478ea28f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P07AtanH3 = N3.frac (9005216174393649252960288537862494321551623848415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9ac2dd6a35dd8c1c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1632580450239483408049 : Int) * (9005216174393649252960288537862494321551623848415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14701739876495462234201840742474265818706896074537185435658529166892335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH3) = N3.frac (-14701739876495462234201840742474265818706896074537185435658529166892335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14701739876495462234201840742474265818706896074537185435658529166892335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19058132173920965507598134046519543225100939590483625603732224502537186837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH3)) = N3.frac (19058132173920965507598134046519543225100939590483625603732224502537186837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19058132173920965507598134046519543225100939590483625603732224502537186837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19058132173920965507598134046519543225100939590483625603732224502537186837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH3)) = q11EdgeS001G013082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P07AtanDown ^ 2) 2 3 q11EdgeS001G013082P07AtanH3 q11EdgeS001G013082P07AtanH2 q11EdgeS001G013082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba9e2dfc74377c26 : q11EdgeS001G013082P07AtanH1 = N3.frac (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanH1_exact : hsum (-q11EdgeS001G013082P07AtanDown ^ 2) 1 5 = q11EdgeS001G013082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge8 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (-1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P07AtanH1 = N3.frac (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ba9e2dfc74377c26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P07AtanH2 = N3.frac (19058132173920965507598134046519543225100939590483625603732224502537186837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c1903d0478ea28f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1632580450239483408049 : Int) * (19058132173920965507598134046519543225100939590483625603732224502537186837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-31113934005223474576887930119759375158003382570484514980933765825564734925955125801081822651013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH2) = N3.frac (-31113934005223474576887930119759375158003382570484514980933765825564734925955125801081822651013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-31113934005223474576887930119759375158003382570484514980933765825564734925955125801081822651013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH2)) = N3.frac (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH2)) = q11EdgeS001G013082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P07AtanDown ^ 2) 1 4 q11EdgeS001G013082P07AtanH2 q11EdgeS001G013082P07AtanH1 q11EdgeS001G013082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_affbe1e4b949d306 : q11EdgeS001G013082P07AtanH0 = N3.frac (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanH0_exact : hsum (-q11EdgeS001G013082P07AtanDown ^ 2) 0 6 = q11EdgeS001G013082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge8 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (-1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P07AtanH0 = N3.frac (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_affbe1e4b949d306
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P07AtanH1 = N3.frac (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ba9e2dfc74377c26
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1632580450239483408049 : Int) * (9605858825716070061228776408262399579397167411655819974428570363216090668498419230747829155519867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15682337326624457041612452922640335498332927155183051635651919790117750812715737273549532881990395507872453389487209483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH1) = N3.frac (-15682337326624457041612452922640335498332927155183051635651919790117750812715737273549532881990395507872453389487209483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15682337326624457041612452922640335498332927155183051635651919790117750812715737273549532881990395507872453389487209483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH1)) = N3.frac (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P07AtanDown ^ 2)) * q11EdgeS001G013082P07AtanH1)) = q11EdgeS001G013082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P07AtanDown ^ 2) 0 5 q11EdgeS001G013082P07AtanH1 q11EdgeS001G013082P07AtanH0 q11EdgeS001G013082P07AtanH1_exact hBridge33
theorem q11EdgeS001G013082P07AtanP0_exact : (q11EdgeS001G013082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a45d02753eba1030 : q11EdgeS001G013082P07AtanP1 = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanP1_exact : (q11EdgeS001G013082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P07AtanP1 = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a45d02753eba1030
  have hBridge2 : q11EdgeS001G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge10 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1632580450239483408049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07AtanP0 * (q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1632580450239483408049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1632580450239483408049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P07AtanP0 * (q11EdgeS001G013082P07AtanDown ^ 2)) = q11EdgeS001G013082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07AtanDown ^ 2) 0 q11EdgeS001G013082P07AtanP0 q11EdgeS001G013082P07AtanP1 q11EdgeS001G013082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_646bbf608415c411 : q11EdgeS001G013082P07AtanP2 = N3.frac (2665318926504154360217692386830763837986401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanP2_exact : (q11EdgeS001G013082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P07AtanP2 = N3.frac (2665318926504154360217692386830763837986401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_646bbf608415c411
  have hBridge2 : q11EdgeS001G013082P07AtanP1 = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a45d02753eba1030
  have hBridge3 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge10 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1632580450239483408049 : Int) * (1632580450239483408049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2665318926504154360217692386830763837986401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07AtanP1 * (q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (2665318926504154360217692386830763837986401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2665318926504154360217692386830763837986401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2665318926504154360217692386830763837986401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P07AtanP1 * (q11EdgeS001G013082P07AtanDown ^ 2)) = q11EdgeS001G013082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07AtanDown ^ 2) 1 q11EdgeS001G013082P07AtanP1 q11EdgeS001G013082P07AtanP2 q11EdgeS001G013082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f857c97d5f2633fe : q11EdgeS001G013082P07AtanP3 = N3.frac (4351347573063968912330379374595438658808118208579300597195941649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanP3_exact : (q11EdgeS001G013082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P07AtanP3 = N3.frac (4351347573063968912330379374595438658808118208579300597195941649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f857c97d5f2633fe
  have hBridge2 : q11EdgeS001G013082P07AtanP2 = N3.frac (2665318926504154360217692386830763837986401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_646bbf608415c411
  have hBridge3 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge10 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2665318926504154360217692386830763837986401 : Int) * (1632580450239483408049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4351347573063968912330379374595438658808118208579300597195941649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07AtanP2 * (q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (4351347573063968912330379374595438658808118208579300597195941649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4351347573063968912330379374595438658808118208579300597195941649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4351347573063968912330379374595438658808118208579300597195941649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P07AtanP2 * (q11EdgeS001G013082P07AtanDown ^ 2)) = q11EdgeS001G013082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07AtanDown ^ 2) 2 q11EdgeS001G013082P07AtanP2 q11EdgeS001G013082P07AtanP3 q11EdgeS001G013082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_263d975288a9a290 : q11EdgeS001G013082P07AtanP4 = N3.frac (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanP4_exact : (q11EdgeS001G013082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P07AtanP4 = N3.frac (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_263d975288a9a290
  have hBridge2 : q11EdgeS001G013082P07AtanP3 = N3.frac (4351347573063968912330379374595438658808118208579300597195941649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f857c97d5f2633fe
  have hBridge3 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge10 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4351347573063968912330379374595438658808118208579300597195941649 : Int) * (1632580450239483408049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07AtanP3 * (q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P07AtanP3 * (q11EdgeS001G013082P07AtanDown ^ 2)) = q11EdgeS001G013082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07AtanDown ^ 2) 3 q11EdgeS001G013082P07AtanP3 q11EdgeS001G013082P07AtanP4 q11EdgeS001G013082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d51f31fce57f3ccd : q11EdgeS001G013082P07AtanP5 = N3.frac (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanP5_exact : (q11EdgeS001G013082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P07AtanP5 = N3.frac (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d51f31fce57f3ccd
  have hBridge2 : q11EdgeS001G013082P07AtanP4 = N3.frac (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_263d975288a9a290
  have hBridge3 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge10 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7103924979981257792081445616258806764809566949237082290594442692991467129134260932801 : Int) * (1632580450239483408049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07AtanP4 * (q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P07AtanP4 * (q11EdgeS001G013082P07AtanDown ^ 2)) = q11EdgeS001G013082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07AtanDown ^ 2) 4 q11EdgeS001G013082P07AtanP4 q11EdgeS001G013082P07AtanP5 q11EdgeS001G013082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0febba13d97922dd : q11EdgeS001G013082P07AtanP6 = N3.frac (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanP6_exact : (q11EdgeS001G013082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P07AtanP6 = N3.frac (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0febba13d97922dd
  have hBridge2 : q11EdgeS001G013082P07AtanP5 = N3.frac (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d51f31fce57f3ccd
  have hBridge3 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40405203257 : Int) * (40405203257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1632580450239483408049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P07AtanDown ^ 2) = (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanDown) := pow_two q11EdgeS001G013082P07AtanDown
  have hBridge10 : (q11EdgeS001G013082P07AtanDown ^ 2) = N3.frac (1632580450239483408049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11597729042285315002492668637035631706116157063537334058148834266663841766059641779051307127526021251515249 : Int) * (1632580450239483408049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P07AtanP5 * (q11EdgeS001G013082P07AtanDown ^ 2)) = N3.frac (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P07AtanP5 * (q11EdgeS001G013082P07AtanDown ^ 2)) = q11EdgeS001G013082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P07AtanDown ^ 2) 5 q11EdgeS001G013082P07AtanP5 q11EdgeS001G013082P07AtanP6 q11EdgeS001G013082P07AtanP5_exact hBridge19
def q11EdgeS001G013082P07AtanSeries : QI := ⟨((1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Rat) / (45045 * 2 ^ 507)), ((1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G013082P07AtanShifted : QI := ⟨((1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Rat) / (45045 * 2 ^ 507)), ((1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G013082P07AtanPositive : QI := ⟨((539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G013082P07AtanValue : QI := ⟨((51451357997 : Rat) / 34359738368), ((823221727953 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_900447e239c53f7e : q11EdgeS001G013082P07AtanSeries.lo = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f82030e4325409ff : q11EdgeS001G013082P07AtanSeries.hi = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanSeries_exact : atser q11EdgeS001G013082P07AtanRatio = q11EdgeS001G013082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P07AtanRatio q11EdgeS001G013082P07AtanDown q11EdgeS001G013082P07AtanUp q11EdgeS001G013082P07AtanH0 q11EdgeS001G013082P07AtanP6 q11EdgeS001G013082P07AtanSeries
    q11EdgeS001G013082P07AtanDown_exact q11EdgeS001G013082P07AtanUp_exact q11EdgeS001G013082P07AtanH0_exact q11EdgeS001G013082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P07AtanDown = N3.frac (40405203257) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082P07AtanUp = N3.frac (80810406515) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P07AtanH0 = N3.frac (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_affbe1e4b949d306
  have hBridge7 : q11EdgeS001G013082P07AtanP6 = N3.frac (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0febba13d97922dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (40405203257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40405203257 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40405203257 : Int) * (8722106556785815253073387479685207461916150053463234401448561625535413509234505687913678151801288496997405369740952306677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (352418488256143277914881115054199765874935129601093402767163867710048704292163848798074773994011162395676198166006415388027183246989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanH0) = N3.frac (352418488256143277914881115054199765874935129601093402767163867710048704292163848798074773994011162395676198166006415388027183246989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40405203257 : Int) * (18934225701609692271836584153374971492139532312688757119491835005638757159419575198057613554387951646436464621524122035812839201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (765041237987453048324779279405700985676478380899108511591773429954741724143211888022113907261403410506153152769171727985490401126662477657 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanP6) = N3.frac (765041237987453048324779279405700985676478380899108511591773429954741724143211888022113907261403410506153152769171727985490401126662477657) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (765041237987453048324779279405700985676478380899108511591773429954741724143211888022113907261403410506153152769171727985490401126662477657 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (765041237987453048324779279405700985676478380899108511591773429954741724143211888022113907261403410506153152769171727985490401126662477657 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanP6) / (13 : Rat)) = N3.frac (765041237987453048324779279405700985676478380899108511591773429954741724143211888022113907261403410506153152769171727985490401126662477657) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((352418488256143277914881115054199765874935129601093402767163867710048704292163848798074773994011162395676198166006415388027183246989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (765041237987453048324779279405700985676478380899108511591773429954741724143211888022113907261403410506153152769171727985490401126662477657 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanH0) - ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanP6) / (13 : Rat))) = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((352418488256143277914881115054199765874935129601093402767163867710048704292163848798074773994011162395676198166006415388027183246989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (765041237987453048324779279405700985676478380899108511591773429954741724143211888022113907261403410506153152769171727985490401126662477657 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1384655381727824031391546931017590096553624575224215425613512589509014265344162989503230862794874234768043216217010351552931569284053348523982310330048119713 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanH0) + ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanP6) / (13 : Rat))) = N3.frac (1384655381727824031391546931017590096553624575224215425613512589509014265344162989503230862794874234768043216217010351552931569284053348523982310330048119713) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80810406515 : Int) * 549755813888 - (40405203257 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G013082P07AtanUp - q11EdgeS001G013082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1384655381727824031391546931017590096553624575224215425613512589509014265344162989503230862794874234768043216217010351552931569284053348523982310330048119713 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanH0) + ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P07AtanUp - q11EdgeS001G013082P07AtanDown)) = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P07AtanSeries.lo = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_900447e239c53f7e
  have hBridge52 : q11EdgeS001G013082P07AtanSeries.hi = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f82030e4325409ff
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanH0) - ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanP6) / (13 : Rat))) = q11EdgeS001G013082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanH0) + ((q11EdgeS001G013082P07AtanDown * q11EdgeS001G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P07AtanUp - q11EdgeS001G013082P07AtanDown)) = q11EdgeS001G013082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_89f64ab3e5d56bc3 : q11EdgeS001G013082P07AtanShifted.lo = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_360fa524b5e54aff : q11EdgeS001G013082P07AtanShifted.hi = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanShifted_exact : atanS q11EdgeS001G013082P07AtanReduced = q11EdgeS001G013082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P07AtanReduced q11EdgeS001G013082P07AtanRatio q11EdgeS001G013082P07AtanIndex q11EdgeS001G013082P07AtanSeries q11EdgeS001G013082P07AtanShifted
    q11EdgeS001G013082P07AtanIndex_exact q11EdgeS001G013082P07AtanRatio_exact q11EdgeS001G013082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P07AtanSeries.lo = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_900447e239c53f7e
  have hBridge5 : q11EdgeS001G013082P07AtanSeries.hi = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f82030e4325409ff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P07AtanSeries.lo) = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P07AtanSeries.hi) = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P07AtanShifted.lo = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89f64ab3e5d56bc3
  have hBridge17 : q11EdgeS001G013082P07AtanShifted.hi = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_360fa524b5e54aff
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P07AtanSeries.lo) = q11EdgeS001G013082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P07AtanSeries.hi) = q11EdgeS001G013082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a0fe0e19e7ccbc8 : q11EdgeS001G013082P07AtanPositive.lo = N3.frac (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81387958ec00483d : q11EdgeS001G013082P07AtanPositive.hi = N3.frac (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P07AtanPositive_exact : atanP q11EdgeS001G013082P07AtanMagnitude = q11EdgeS001G013082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P07AtanMagnitude q11EdgeS001G013082P07AtanReduced q11EdgeS001G013082P07AtanShifted q11EdgeS001G013082P07AtanPositive
    q11EdgeS001G013082P07AtanReduced_exact q11EdgeS001G013082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P07AtanMagnitude = N3.frac (12492679892786105123) (918169953906250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (918169953906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918169953906249999 rfl
  have hInt7 : (1 : Int) * 918169953906250000 < (12492679892786105123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11574509938879855122 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P07AtanShifted.lo = N3.frac (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89f64ab3e5d56bc3
  have hBridge24 : q11EdgeS001G013082P07AtanShifted.hi = N3.frac (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_360fa524b5e54aff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1384655381744989456617252969843589125754800500058498336177031098480016551140833505857617623336661245072302859263994531742429098743077451803336990604904301473 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P07AtanShifted.hi) = N3.frac (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1384655381727818729655767677967965205833218293716384687618332958687028934354293403143082550336490241518665894691375543911582878923978409075502502559077956703 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P07AtanShifted.lo) = N3.frac (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P07AtanPositive.lo = N3.frac (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a0fe0e19e7ccbc8
  have hBridge46 : q11EdgeS001G013082P07AtanPositive.hi = N3.frac (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81387958ec00483d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P07AtanShifted.hi) = q11EdgeS001G013082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P07AtanShifted.lo) = q11EdgeS001G013082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P07AtanValue_exact : atanI q11EdgeS001G013082P07AtanArgument = q11EdgeS001G013082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P07AtanArgument q11EdgeS001G013082P07AtanMagnitude q11EdgeS001G013082P07AtanPositive q11EdgeS001G013082P07AtanValue
    q11EdgeS001G013082P07AtanMagnitude_exact q11EdgeS001G013082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P07AtanArgument = N3.frac (12492679892786105123) (918169953906250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (918169953906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918169953906249999 rfl
  have hInt7 : (0 : Int) * 918169953906250000 ≤ (12492679892786105123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12492679892786105123 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P07AtanPositive.lo = N3.frac (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a0fe0e19e7ccbc8
  have hBridge10 : q11EdgeS001G013082P07AtanPositive.hi = N3.frac (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81387958ec00483d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1646443455904 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236911710288526662508609625648628727592111661815691842048168618882926220427433669618865734923115865061540155977307459158861228310545700284870761972460625742201263275114496 rfl
  have hInt13 : (539053001989067966723406732059938829405114622149932244451891522973269146084129039945247611803420916840184087333932064611485753956706612211566082716516930142033780999319971 : Int) * 1099511627776 < ((1646443455904 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123073348140872044851605535224416203588549082725347839207385237747665446708915366818431387412871324291149518550343769841651934094506564192881150931014574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P07AtanPositive.lo) = N3.frac (1646443455904) 1099511627776 := root129_rdn_cert (1646443455904 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1646443455906 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 237022897725494771267612227402145685924790828116532337231763657307107129892693080561458284986605824669830447869299145037407256054934782226389266751375167210190240871350271 rfl
  have hInt17 : (539053001989395472351150514390118810916494215989082046449994116776864763816932308624048288053687222484437928379507473806365623453213792358793274841672118999861078161493597 : Int) * 1099511627776 ≤ (1646443455906 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122962160703903936092602933470899245255869916424507344023790199323484537243655955875838837349381364682859226658352083963105906350117482251362646152100032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G013082P07AtanPositive.hi) = N3.frac (1646443455906) 1099511627776 := root129_rup_cert (1646443455906 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P07AtanValue.lo = N3.frac (51451357997) (34359738368) := rfl
  have hBridge20 : q11EdgeS001G013082P07AtanValue.hi = N3.frac (823221727953) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646443455904 : Int) * 34359738368 = (51451357997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P07AtanPositive.lo) = q11EdgeS001G013082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646443455906 : Int) * 549755813888 = (823221727953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P07AtanPositive.hi) = q11EdgeS001G013082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P07 : EV := ⟨⟨((-451206468723 : Rat) / 549755813888), ((-225603234361 : Rat) / 274877906944)⟩, ⟨((543782488979 : Rat) / 2199023255552), ((543782488981 : Rat) / 2199023255552)⟩, ⟨((51451357997 : Rat) / 34359738368), ((823221727953 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G013082P07AtU_exact : edge q11EdgeS001G013082P07U q11EdgeS001G013082Y = q11EdgeS001G013082P07 := by
  refine q11Edge082_exact q11EdgeS001G013082P07U q11EdgeS001G013082Y q11EdgeS001G013082P07LogArgument q11EdgeS001G013082P07AtanArgument q11EdgeS001G013082P07LogValue q11EdgeS001G013082P07AtanValue q11EdgeS001G013082P07
    q11EdgeS001G013082P07LogArgument_exact q11EdgeS001G013082P07AtanArgument_exact q11EdgeS001G013082P07LogValue_exact q11EdgeS001G013082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P07U = N3.frac (12492679892786105123) (9782086717545400625) := rfl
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
  have hInt17 : 0 < (9782086717545400625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9782086717545400624 rfl
  have hInt18 : (0 : Int) * 9782086717545400625 ≤ (12492679892786105123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12492679892786105123 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P07LogValue.lo = N3.frac (543782488979) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082P07LogValue.hi = N3.frac (543782488981) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543782488979 : Int) * (2199023255552 : Int) = (543782488979 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.lo) = N3.frac (543782488979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543782488981 : Int) * (2199023255552 : Int) = (543782488981 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.hi) = N3.frac (543782488981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P07AtanValue.lo = N3.frac (51451357997) (34359738368) := rfl
  have hBridge37 : q11EdgeS001G013082P07AtanValue.hi = N3.frac (823221727953) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543782488979 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655240766573 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655240766573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21511036179708664360751595520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12492679892786105123 : Int) * (-1655240766573 : Int) * (21511036179708664360751595520000 : Int) = (-20678393042286376096517482453479 : Int) * 9782086717545400625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.lo) - (1 : Rat))) = N3.frac (-20678393042286376096517482453479) (21511036179708664360751595520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (33610994030794788063674368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (51451357997 : Int) * (33610994030794788063674368 : Int) = (4724109100051945732578125 : Int) * 15651338748072641 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.lo) = N3.frac (4724109100051945732578125) (33610994030794788063674368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21511036179708664360751595520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (33610994030794788063674368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21511036179708664360751595520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20678393042286376096517482453479 : Int) * 33610994030794788063674368 + (4724109100051945732578125 : Int) * 21511036179708664360751595520000) * (21511036179708664360751595520000 : Int) = (-17654963218253130827667482453479 : Int) * 21511036179708664360751595520000 * 33610994030794788063674368 := rfl
  have hBridge57 : ((q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.lo)) = N3.frac (-17654963218253130827667482453479) (21511036179708664360751595520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543782488981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655240766571 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655240766571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9782086717545400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21511036179708664360751595520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12492679892786105123 : Int) * (-1655240766571 : Int) * (21511036179708664360751595520000 : Int) = (-20678393042261390736731910243233 : Int) * 9782086717545400625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20678393042261390736731910243233) (21511036179708664360751595520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (823221727953 : Int) * (537775904492716609018789888 : Int) = (75585745600922948716640625 : Int) * 15651338748072641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.hi) = N3.frac (75585745600922948716640625) (537775904492716609018789888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21511036179708664360751595520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21511036179708664360751595520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20678393042261390736731910243233 : Int) * 537775904492716609018789888 + (75585745600922948716640625 : Int) * 21511036179708664360751595520000) * (21511036179708664360751595520000 : Int) = (-17654963218224472788066285243233 : Int) * 21511036179708664360751595520000 * 537775904492716609018789888 := rfl
  have hBridge77 : ((q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.hi)) = N3.frac (-17654963218224472788066285243233) (21511036179708664360751595520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21511036179708664360751595520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-902412937446 : Int) * 21511036179708664360751595520000 ≤ (-17654963218253130827667482453479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11170314746179375845840357687296 rfl
  have hInt80 : (-17654963218253130827667482453479 : Int) * 1099511627776 < ((-902412937446 : Int)+1) * 21511036179708664360751595520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10340721433529288514911237832703 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.lo))) = N3.frac (-902412937446) 1099511627776 := root129_rdn_cert (-902412937446 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21511036179708664360751595520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-902412937444 : Int)-1) * 21511036179708664360751595520000 < (-17654963218224472788066285243233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21169126337252126001058327560191 rfl
  have hInt84 : (-17654963218224472788066285243233 : Int) * 1099511627776 ≤ (-902412937444 : Int) * 21511036179708664360751595520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341909842456538359693267959808 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.hi))) = N3.frac (-902412937444) 1099511627776 := root129_rup_cert (-902412937444 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P07.g.lo = N3.frac (-451206468723) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-902412937446 : Int) * 549755813888 = (-451206468723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.lo))) = q11EdgeS001G013082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P07.g.hi = N3.frac (-225603234361) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-902412937444 : Int) * 274877906944 = (-225603234361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P07AtanValue.hi))) = q11EdgeS001G013082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P07.l.lo = N3.frac (543782488979) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543782488979 : Int) * 2199023255552 = (543782488979 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.lo) = q11EdgeS001G013082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P07.l.hi = N3.frac (543782488981) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543782488981 : Int) * 2199023255552 = (543782488981 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P07LogValue.hi) = q11EdgeS001G013082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P07.a.lo = N3.frac (51451357997) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (51451357997 : Int) * 34359738368 = (51451357997 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS001G013082P07AtanValue.lo = q11EdgeS001G013082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P07.a.hi = N3.frac (823221727953) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823221727953 : Int) * 549755813888 = (823221727953 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G013082P07AtanValue.hi = q11EdgeS001G013082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P07_exact : edge (q11EdgeS001G013082X - pinnedEdge 7) q11EdgeS001G013082Y = q11EdgeS001G013082P07 := by
  rw [q11EdgeS001G013082P07U_exact]
  exact q11EdgeS001G013082P07AtU_exact

end Li2Lean.P0.Q11Data
end
