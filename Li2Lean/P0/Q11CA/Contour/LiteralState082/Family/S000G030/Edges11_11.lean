/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082F02U : Rat := ((39261491030616923549 : Rat) / 8004379534691005000)
def q11EdgeS000G030082F02LogArgument : Rat := ((1541648411690197932234899125605310755401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082F02AtanArgument : Rat := ((39261491030616923549 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082F02U_exact : q11EdgeS000G030082X + frequencyEdge 2 = q11EdgeS000G030082F02U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 2 + (5 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (39261491030616923549 : Int) * 8004379534691005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G030082X + frequencyEdge 2) = N3.frac (39261491030616923549) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082F02U = N3.frac (39261491030616923549) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (39261491030616923549 : Int) * 8004379534691005000 = (39261491030616923549 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X + frequencyEdge 2) = q11EdgeS000G030082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082F02LogArgument_exact : q11EdgeS000G030082F02U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082F02LogArgument := by
  have hBridge1 : q11EdgeS000G030082F02U = N3.frac (39261491030616923549) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39261491030616923549 : Int) * (39261491030616923549 : Int) * (64070091735380189716260827910025000000 : Int) = (1541464677947213137670899125605310755401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082F02U * q11EdgeS000G030082F02U) = N3.frac (1541464677947213137670899125605310755401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02U ^ 2) = (q11EdgeS000G030082F02U * q11EdgeS000G030082F02U) := pow_two q11EdgeS000G030082F02U
  have hBridge8 : (q11EdgeS000G030082F02U ^ 2) = N3.frac (1541464677947213137670899125605310755401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1541464677947213137670899125605310755401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (1541648411690197932234899125605310755401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082F02U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (1541648411690197932234899125605310755401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082F02LogArgument = N3.frac (1541648411690197932234899125605310755401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1541648411690197932234899125605310755401 : Int) * 64070091735380189716260827910025000000 = (1541648411690197932234899125605310755401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082F02U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082F02AtanArgument_exact : q11EdgeS000G030082F02U / q11EdgeS000G030082Y = q11EdgeS000G030082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G030082F02U = N3.frac (39261491030616923549) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39261491030616923549 : Int) * 1600875906938201 * (428641742000000000 : Int) = (39261491030616923549 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082F02U / q11EdgeS000G030082Y) = N3.frac (39261491030616923549) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082F02AtanArgument = N3.frac (39261491030616923549) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39261491030616923549 : Int) * 428641742000000000 = (39261491030616923549 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082F02U / q11EdgeS000G030082Y) = q11EdgeS000G030082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082F02LogK : Int := 5
def q11EdgeS000G030082F02LogDown : Rat := ((206690183541 : Rat) / 274877906944)
def q11EdgeS000G030082F02LogUp : Rat := ((826760734165 : Rat) / 1099511627776)
def q11EdgeS000G030082F02LogY : Rat := ((-68187723403 : Rat) / 481568090485)
theorem q11EdgeS000G030082F02LogK_exact : logRed q11EdgeS000G030082F02LogArgument = q11EdgeS000G030082F02LogK := by
  have hBridge1 : q11EdgeS000G030082F02LogArgument = N3.frac (1541648411690197932234899125605310755401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1796104184691735410012741304504404601 : Int) * 1541648411690197932234899125605310755401 + (-43217686888858969009489848327064677722 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082F02LogArgument.num = (1541648411690197932234899125605310755401 : Int) ∧ q11EdgeS000G030082F02LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (1796104184691735410012741304504404601) (-43217686888858969009489848327064677722) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1541648411690197932234899125605310755401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1541648411690197932234899125605310755401 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1541648411690197932234899125605310755401 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64070091735380189716260827910025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64070091735380189716260827910025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64070091735380189716260827910025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2050242935532166070920346493120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1541648411690197932234899125605310755401 : Int) * 1 * (2050242935532166070920346493120800000000 : Int) = (1541648411690197932234899125605310755401 : Int) * 64070091735380189716260827910025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082F02LogArgument / pow2z (5 : Int)) = N3.frac (1541648411690197932234899125605310755401) (2050242935532166070920346493120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2050242935532166070920346493120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050242935532166070920346493120799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1541648411690197932234899125605310755401 : Int) * 3 ≤ (4 : Int) * 2050242935532166070920346493120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3576026507058070486976688595667267733797 rfl
  have hBridge42 : (q11EdgeS000G030082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2050242935532166070920346493120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050242935532166070920346493120799999999 rfl
  have hInt45 : (2 : Int) * 2050242935532166070920346493120800000000 ≤ (1541648411690197932234899125605310755401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524459364006261654864004390574332266203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G030082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1541648411690197932234899125605310755401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G030082F02LogDown_exact : rdn (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK) = q11EdgeS000G030082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogArgument = N3.frac (1541648411690197932234899125605310755401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2050242935532166070920346493120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1541648411690197932234899125605310755401 : Int) * 1 * (2050242935532166070920346493120800000000 : Int) = (1541648411690197932234899125605310755401 : Int) * 64070091735380189716260827910025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK) = N3.frac (1541648411690197932234899125605310755401) (2050242935532166070920346493120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2050242935532166070920346493120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826760734164 : Int) * 2050242935532166070920346493120800000000 ≤ (1541648411690197932234899125605310755401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646373063946321371638926442262493618176 rfl
  have hInt18 : (1541648411690197932234899125605310755401 : Int) * 1099511627776 < ((826760734164 : Int)+1) * 2050242935532166070920346493120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403869871585844699281420050858306381823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK)) = N3.frac (826760734164) 1099511627776 := root129_rdn_cert (826760734164 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F02LogDown = N3.frac (206690183541) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826760734164 : Int) * 274877906944 = (206690183541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK)) = q11EdgeS000G030082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F02LogUp_exact : rup (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK) = q11EdgeS000G030082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogArgument = N3.frac (1541648411690197932234899125605310755401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2050242935532166070920346493120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1541648411690197932234899125605310755401 : Int) * 1 * (2050242935532166070920346493120800000000 : Int) = (1541648411690197932234899125605310755401 : Int) * 64070091735380189716260827910025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK) = N3.frac (1541648411690197932234899125605310755401) (2050242935532166070920346493120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2050242935532166070920346493120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826760734165 : Int)-1) * 2050242935532166070920346493120800000000 < (1541648411690197932234899125605310755401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646373063946321371638926442262493618175 rfl
  have hInt18 : (1541648411690197932234899125605310755401 : Int) * 1099511627776 ≤ (826760734165 : Int) * 2050242935532166070920346493120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1403869871585844699281420050858306381824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK)) = N3.frac (826760734165) 1099511627776 := root129_rup_cert (826760734165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F02LogUp = N3.frac (826760734165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826760734165 : Int) * 1099511627776 = (826760734165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082F02LogArgument / pow2z q11EdgeS000G030082F02LogK)) = q11EdgeS000G030082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F02LogY_exact : logCoordinate q11EdgeS000G030082F02LogDown = q11EdgeS000G030082F02LogY := by
  have hBridge1 : q11EdgeS000G030082F02LogDown = N3.frac (206690183541) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206690183541 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68187723403 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082F02LogDown - (1 : Rat)) = N3.frac (-68187723403) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206690183541 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481568090485 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082F02LogDown + (1 : Rat)) = N3.frac (481568090485) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68187723403 : Int) * 274877906944 * (481568090485 : Int) = (-68187723403 : Int) * 274877906944 * (481568090485 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082F02LogDown - (1 : Rat)) / (q11EdgeS000G030082F02LogDown + (1 : Rat))) = N3.frac (-68187723403) (481568090485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082F02LogDown = ((q11EdgeS000G030082F02LogDown - (1 : Rat)) / (q11EdgeS000G030082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082F02LogDown = N3.frac (-68187723403) (481568090485) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt23 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68187723403 : Int) * 481568090485 = (-68187723403 : Int) * 481568090485 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082F02LogDown = q11EdgeS000G030082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082F02LogH0 : Rat := ((467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412 : Rat) / 464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125)
def q11EdgeS000G030082F02LogH1 : Rat := ((676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343 : Rat) / 2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125)
def q11EdgeS000G030082F02LogH2 : Rat := ((1753807695491696404554768891046865623593383650299218291507878080505840352 : Rat) / 8643297216549738842941974449223309598118630419093881236918140873809328125)
def q11EdgeS000G030082F02LogH3 : Rat := ((5408731529236847479495067486917735733663121741503 : Rat) / 37270399080867418240302610904013154595982749833125)
def q11EdgeS000G030082F02LogH4 : Rat := ((2592832174113016927991156 : Rat) / 22958874751563545605987275)
def q11EdgeS000G030082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F02LogP1 : Rat := ((4649565622884033900409 : Rat) / 231907825773369147535225)
def q11EdgeS000G030082F02LogP2 : Rat := ((21618460481504994148830032215868349730367281 : Rat) / 53781239654931339452096119630610612692615800625)
def q11EdgeS000G030082F02LogP3 : Rat := ((100516450674482639556013957495856898207979901446204472894546117929 : Rat) / 12472290355771628921994191124420360170445354140106610731483608764515625)
def q11EdgeS000G030082F02LogP4 : Rat := ((467357833590393143460491586779766128217283072011729354317280021278143759614503155332961 : Rat) / 2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625)
def q11EdgeS000G030082F02LogP5 : Rat := ((2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049 : Rat) / 670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625)
def q11EdgeS000G030082F02LogP6 : Rat := ((10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041 : Rat) / 155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625)
theorem q11EdgeS000G030082F02LogH6_exact : hsum (q11EdgeS000G030082F02LogY ^ 2) 6 0 = q11EdgeS000G030082F02LogH6 := by
  have hBridge1 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt2 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge6 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge8 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082F02LogH5_exact : hsum (q11EdgeS000G030082F02LogY ^ 2) 5 1 = q11EdgeS000G030082F02LogH5 := by
  have hBridge1 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt2 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge6 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge8 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4649565622884033900409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231907825773369147535225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH6)) = q11EdgeS000G030082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 5 0 q11EdgeS000G030082F02LogH6 q11EdgeS000G030082F02LogH5 q11EdgeS000G030082F02LogH6_exact hBridge32
theorem q11EdgeS000G030082F02LogH4_exact : hsum (q11EdgeS000G030082F02LogY ^ 2) 4 2 = q11EdgeS000G030082F02LogH4 := by
  have hBridge1 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt2 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge6 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge8 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogH4 = N3.frac (2592832174113016927991156) (22958874751563545605987275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2550986083507060622887475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4649565622884033900409 : Int) * (1 : Int) * (2550986083507060622887475 : Int) = (4649565622884033900409 : Int) * 231907825773369147535225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH5) = N3.frac (4649565622884033900409) (2550986083507060622887475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2550986083507060622887475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22958874751563545605987275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2550986083507060622887475 + (4649565622884033900409 : Int) * 9) * (22958874751563545605987275 : Int) = (2592832174113016927991156 : Int) * 9 * 2550986083507060622887475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH5)) = N3.frac (2592832174113016927991156) (22958874751563545605987275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22958874751563545605987275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22958874751563545605987275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2592832174113016927991156 : Int) * 22958874751563545605987275 = (2592832174113016927991156 : Int) * 22958874751563545605987275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH5)) = q11EdgeS000G030082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 4 1 q11EdgeS000G030082F02LogH5 q11EdgeS000G030082F02LogH4 q11EdgeS000G030082F02LogH5_exact hBridge32
theorem q11EdgeS000G030082F02LogH3_exact : hsum (q11EdgeS000G030082F02LogY ^ 2) 3 3 = q11EdgeS000G030082F02LogH3 := by
  have hBridge1 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt2 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge6 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge8 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogH3 = N3.frac (5408731529236847479495067486917735733663121741503) (37270399080867418240302610904013154595982749833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F02LogH4 = N3.frac (2592832174113016927991156) (22958874751563545605987275) := rfl
  have hInt19 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22958874751563545605987275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5324342725838202605757515843430450656568964261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4649565622884033900409 : Int) * (2592832174113016927991156 : Int) * (5324342725838202605757515843430450656568964261875 : Int) = (12055543342663553391078806212469296727736782804 : Int) * 231907825773369147535225 * 22958874751563545605987275 := rfl
  have hBridge23 : ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH4) = N3.frac (12055543342663553391078806212469296727736782804) (5324342725838202605757515843430450656568964261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5324342725838202605757515843430450656568964261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37270399080867418240302610904013154595982749833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5324342725838202605757515843430450656568964261875 + (12055543342663553391078806212469296727736782804 : Int) * 7) * (37270399080867418240302610904013154595982749833125 : Int) = (5408731529236847479495067486917735733663121741503 : Int) * 7 * 5324342725838202605757515843430450656568964261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH4)) = N3.frac (5408731529236847479495067486917735733663121741503) (37270399080867418240302610904013154595982749833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37270399080867418240302610904013154595982749833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37270399080867418240302610904013154595982749833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5408731529236847479495067486917735733663121741503 : Int) * 37270399080867418240302610904013154595982749833125 = (5408731529236847479495067486917735733663121741503 : Int) * 37270399080867418240302610904013154595982749833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH4)) = q11EdgeS000G030082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 3 2 q11EdgeS000G030082F02LogH4 q11EdgeS000G030082F02LogH3 q11EdgeS000G030082F02LogH4_exact hBridge32
theorem q11EdgeS000G030082F02LogH2_exact : hsum (q11EdgeS000G030082F02LogY ^ 2) 2 4 = q11EdgeS000G030082F02LogH2 := by
  have hBridge1 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt2 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge6 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge8 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogH2 = N3.frac (1753807695491696404554768891046865623593383650299218291507878080505840352) (8643297216549738842941974449223309598118630419093881236918140873809328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F02LogH3 = N3.frac (5408731529236847479495067486917735733663121741503) (37270399080867418240302610904013154595982749833125) := rfl
  have hInt19 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37270399080867418240302610904013154595982749833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4649565622884033900409 : Int) * (5408731529236847479495067486917735733663121741503 : Int) * (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) = (25148252181748635966374001202203703969657566480442044124249905743974727 : Int) * 231907825773369147535225 * 37270399080867418240302610904013154595982749833125 := rfl
  have hBridge23 : ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH3) = N3.frac (25148252181748635966374001202203703969657566480442044124249905743974727) (8643297216549738842941974449223309598118630419093881236918140873809328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8643297216549738842941974449223309598118630419093881236918140873809328125 + (25148252181748635966374001202203703969657566480442044124249905743974727 : Int) * 5) * (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) = (1753807695491696404554768891046865623593383650299218291507878080505840352 : Int) * 5 * 8643297216549738842941974449223309598118630419093881236918140873809328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH3)) = N3.frac (1753807695491696404554768891046865623593383650299218291507878080505840352) (8643297216549738842941974449223309598118630419093881236918140873809328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1753807695491696404554768891046865623593383650299218291507878080505840352 : Int) * 8643297216549738842941974449223309598118630419093881236918140873809328125 = (1753807695491696404554768891046865623593383650299218291507878080505840352 : Int) * 8643297216549738842941974449223309598118630419093881236918140873809328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH3)) = q11EdgeS000G030082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 2 3 q11EdgeS000G030082F02LogH3 q11EdgeS000G030082F02LogH2 q11EdgeS000G030082F02LogH3_exact hBridge32
theorem q11EdgeS000G030082F02LogH1_exact : hsum (q11EdgeS000G030082F02LogY ^ 2) 1 5 = q11EdgeS000G030082F02LogH1 := by
  have hBridge1 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt2 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge6 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge8 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogH1 = N3.frac (676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343) (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F02LogH2 = N3.frac (1753807695491696404554768891046865623593383650299218291507878080505840352) (8643297216549738842941974449223309598118630419093881236918140873809328125) := rfl
  have hInt19 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8643297216549738842941974449223309598118630419093881236918140873809328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4649565622884033900409 : Int) * (1753807695491696404554768891046865623593383650299218291507878080505840352 : Int) * (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) = (8154443970107661446691701789557203930127124903527474384288552491452730292340393098082821503968 : Int) * 231907825773369147535225 * 8643297216549738842941974449223309598118630419093881236918140873809328125 := rfl
  have hBridge23 : ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH2) = N3.frac (8154443970107661446691701789557203930127124903527474384288552491452730292340393098082821503968) (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 + (8154443970107661446691701789557203930127124903527474384288552491452730292340393098082821503968 : Int) * 3) * (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) = (676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343 : Int) * 3 * 2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH2)) = N3.frac (676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343) (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343 : Int) * 2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 = (676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343 : Int) * 2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH2)) = q11EdgeS000G030082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 1 4 q11EdgeS000G030082F02LogH2 q11EdgeS000G030082F02LogH1 q11EdgeS000G030082F02LogH2_exact hBridge32
theorem q11EdgeS000G030082F02LogH0_exact : hsum (q11EdgeS000G030082F02LogY ^ 2) 0 6 = q11EdgeS000G030082F02LogH0 := by
  have hBridge1 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt2 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge6 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge8 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F02LogH0 = N3.frac (467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412) (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F02LogH1 = N3.frac (676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343) (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125) := rfl
  have hInt19 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4649565622884033900409 : Int) * (676303865637795441327139855286752667498980359393648927763597607245763014163455328717735161738343 : Int) * (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) = (3144519204293076332064452099171851112437439578886723513812036841525031698032952542388882474234184015688577822978682287 : Int) * 231907825773369147535225 * 2004448265003063339641344460491586390706559703470364360137927164262930851613344806858957020703125 := rfl
  have hBridge23 : ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH1) = N3.frac (3144519204293076332064452099171851112437439578886723513812036841525031698032952542388882474234184015688577822978682287) (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 + (3144519204293076332064452099171851112437439578886723513812036841525031698032952542388882474234184015688577822978682287 : Int) * 1) * (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) = (467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412 : Int) * 1 * 464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH1)) = N3.frac (467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412) (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412 : Int) * 464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 = (467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412 : Int) * 464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F02LogY ^ 2) * q11EdgeS000G030082F02LogH1)) = q11EdgeS000G030082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 0 5 q11EdgeS000G030082F02LogH1 q11EdgeS000G030082F02LogH0 q11EdgeS000G030082F02LogH1_exact hBridge32
theorem q11EdgeS000G030082F02LogP0_exact : (q11EdgeS000G030082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F02LogP0 := by
  have hBridge1 : q11EdgeS000G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082F02LogP1_exact : (q11EdgeS000G030082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F02LogP1 := by
  have hBridge1 : q11EdgeS000G030082F02LogP1 = N3.frac (4649565622884033900409) (231907825773369147535225) := rfl
  have hBridge2 : q11EdgeS000G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt4 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge8 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge10 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4649565622884033900409 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 1 * 231907825773369147535225 := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogP0 * (q11EdgeS000G030082F02LogY ^ 2)) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4649565622884033900409 : Int) * 231907825773369147535225 = (4649565622884033900409 : Int) * 231907825773369147535225 := rfl
  have hBridge19 : (q11EdgeS000G030082F02LogP0 * (q11EdgeS000G030082F02LogY ^ 2)) = q11EdgeS000G030082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 0 q11EdgeS000G030082F02LogP0 q11EdgeS000G030082F02LogP1 q11EdgeS000G030082F02LogP0_exact hBridge19
theorem q11EdgeS000G030082F02LogP2_exact : (q11EdgeS000G030082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F02LogP2 := by
  have hBridge1 : q11EdgeS000G030082F02LogP2 = N3.frac (21618460481504994148830032215868349730367281) (53781239654931339452096119630610612692615800625) := rfl
  have hBridge2 : q11EdgeS000G030082F02LogP1 = N3.frac (4649565622884033900409) (231907825773369147535225) := rfl
  have hBridge3 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt4 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge8 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge10 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge9.trans hBridge8
  have hInt11 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53781239654931339452096119630610612692615800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4649565622884033900409 : Int) * (4649565622884033900409 : Int) * (53781239654931339452096119630610612692615800625 : Int) = (21618460481504994148830032215868349730367281 : Int) * 231907825773369147535225 * 231907825773369147535225 := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogP1 * (q11EdgeS000G030082F02LogY ^ 2)) = N3.frac (21618460481504994148830032215868349730367281) (53781239654931339452096119630610612692615800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53781239654931339452096119630610612692615800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53781239654931339452096119630610612692615800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21618460481504994148830032215868349730367281 : Int) * 53781239654931339452096119630610612692615800625 = (21618460481504994148830032215868349730367281 : Int) * 53781239654931339452096119630610612692615800625 := rfl
  have hBridge19 : (q11EdgeS000G030082F02LogP1 * (q11EdgeS000G030082F02LogY ^ 2)) = q11EdgeS000G030082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 1 q11EdgeS000G030082F02LogP1 q11EdgeS000G030082F02LogP2 q11EdgeS000G030082F02LogP1_exact hBridge19
theorem q11EdgeS000G030082F02LogP3_exact : (q11EdgeS000G030082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F02LogP3 := by
  have hBridge1 : q11EdgeS000G030082F02LogP3 = N3.frac (100516450674482639556013957495856898207979901446204472894546117929) (12472290355771628921994191124420360170445354140106610731483608764515625) := rfl
  have hBridge2 : q11EdgeS000G030082F02LogP2 = N3.frac (21618460481504994148830032215868349730367281) (53781239654931339452096119630610612692615800625) := rfl
  have hBridge3 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt4 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge8 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge10 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge9.trans hBridge8
  have hInt11 : (53781239654931339452096119630610612692615800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12472290355771628921994191124420360170445354140106610731483608764515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21618460481504994148830032215868349730367281 : Int) * (4649565622884033900409 : Int) * (12472290355771628921994191124420360170445354140106610731483608764515625 : Int) = (100516450674482639556013957495856898207979901446204472894546117929 : Int) * 53781239654931339452096119630610612692615800625 * 231907825773369147535225 := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogP2 * (q11EdgeS000G030082F02LogY ^ 2)) = N3.frac (100516450674482639556013957495856898207979901446204472894546117929) (12472290355771628921994191124420360170445354140106610731483608764515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12472290355771628921994191124420360170445354140106610731483608764515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12472290355771628921994191124420360170445354140106610731483608764515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100516450674482639556013957495856898207979901446204472894546117929 : Int) * 12472290355771628921994191124420360170445354140106610731483608764515625 = (100516450674482639556013957495856898207979901446204472894546117929 : Int) * 12472290355771628921994191124420360170445354140106610731483608764515625 := rfl
  have hBridge19 : (q11EdgeS000G030082F02LogP2 * (q11EdgeS000G030082F02LogY ^ 2)) = q11EdgeS000G030082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 2 q11EdgeS000G030082F02LogP2 q11EdgeS000G030082F02LogP3 q11EdgeS000G030082F02LogP2_exact hBridge19
theorem q11EdgeS000G030082F02LogP4_exact : (q11EdgeS000G030082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F02LogP4 := by
  have hBridge1 : q11EdgeS000G030082F02LogP4 = N3.frac (467357833590393143460491586779766128217283072011729354317280021278143759614503155332961) (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625) := rfl
  have hBridge2 : q11EdgeS000G030082F02LogP3 = N3.frac (100516450674482639556013957495856898207979901446204472894546117929) (12472290355771628921994191124420360170445354140106610731483608764515625) := rfl
  have hBridge3 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt4 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge8 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge10 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge9.trans hBridge8
  have hInt11 : (12472290355771628921994191124420360170445354140106610731483608764515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100516450674482639556013957495856898207979901446204472894546117929 : Int) * (4649565622884033900409 : Int) * (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 : Int) = (467357833590393143460491586779766128217283072011729354317280021278143759614503155332961 : Int) * 12472290355771628921994191124420360170445354140106610731483608764515625 * 231907825773369147535225 := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogP3 * (q11EdgeS000G030082F02LogY ^ 2)) = N3.frac (467357833590393143460491586779766128217283072011729354317280021278143759614503155332961) (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467357833590393143460491586779766128217283072011729354317280021278143759614503155332961 : Int) * 2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 = (467357833590393143460491586779766128217283072011729354317280021278143759614503155332961 : Int) * 2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 := rfl
  have hBridge19 : (q11EdgeS000G030082F02LogP3 * (q11EdgeS000G030082F02LogY ^ 2)) = q11EdgeS000G030082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 3 q11EdgeS000G030082F02LogP3 q11EdgeS000G030082F02LogP4 q11EdgeS000G030082F02LogP3_exact hBridge19
theorem q11EdgeS000G030082F02LogP5_exact : (q11EdgeS000G030082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F02LogP5 := by
  have hBridge1 : q11EdgeS000G030082F02LogP5 = N3.frac (2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049) (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625) := rfl
  have hBridge2 : q11EdgeS000G030082F02LogP4 = N3.frac (467357833590393143460491586779766128217283072011729354317280021278143759614503155332961) (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625) := rfl
  have hBridge3 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt4 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge8 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge10 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge9.trans hBridge8
  have hInt11 : (2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (467357833590393143460491586779766128217283072011729354317280021278143759614503155332961 : Int) * (4649565622884033900409 : Int) * (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 : Int) = (2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049 : Int) * 2892421738821159220261680318169677331466897119004854776533805431836841055719112275409750390625 * 231907825773369147535225 := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogP4 * (q11EdgeS000G030082F02LogY ^ 2)) = N3.frac (2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049) (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049 : Int) * 670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 = (2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049 : Int) * 670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 := rfl
  have hBridge19 : (q11EdgeS000G030082F02LogP4 * (q11EdgeS000G030082F02LogY ^ 2)) = q11EdgeS000G030082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 4 q11EdgeS000G030082F02LogP4 q11EdgeS000G030082F02LogP5 q11EdgeS000G030082F02LogP4_exact hBridge19
theorem q11EdgeS000G030082F02LogP6_exact : (q11EdgeS000G030082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F02LogP6 := by
  have hBridge1 : q11EdgeS000G030082F02LogP6 = N3.frac (10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041) (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625) := rfl
  have hBridge2 : q11EdgeS000G030082F02LogP5 = N3.frac (2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049) (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625) := rfl
  have hBridge3 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hInt4 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge8 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge10 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge9.trans hBridge8
  have hInt11 : (670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2173010916647448957814031404196538944012569668277036334597261190776669925195793784922093947720377101909081049 : Int) * (4649565622884033900409 : Int) * (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 : Int) = (10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041 : Int) * 670775236669642833214055330317553619006421977761338069062727894576665685356453561412018782960873743311756699697265625 * 231907825773369147535225 := rfl
  have hBridge15 : (q11EdgeS000G030082F02LogP5 * (q11EdgeS000G030082F02LogY ^ 2)) = N3.frac (10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041) (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041 : Int) * 155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 = (10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041 : Int) * 155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 := rfl
  have hBridge19 : (q11EdgeS000G030082F02LogP5 * (q11EdgeS000G030082F02LogY ^ 2)) = q11EdgeS000G030082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02LogY ^ 2) 5 q11EdgeS000G030082F02LogP5 q11EdgeS000G030082F02LogP6 q11EdgeS000G030082F02LogP5_exact hBridge19
def q11EdgeS000G030082F02LogPositive : QI := ⟨((874284876667 : Rat) / 274877906944), ((3497139506711 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082F02LogPositive_exact : logPos q11EdgeS000G030082F02LogArgument q11EdgeS000G030082F02LogK = q11EdgeS000G030082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082F02LogArgument q11EdgeS000G030082F02LogK q11EdgeS000G030082F02LogDown q11EdgeS000G030082F02LogUp q11EdgeS000G030082F02LogY q11EdgeS000G030082F02LogH0 q11EdgeS000G030082F02LogP6 q11EdgeS000G030082F02LogPositive
    q11EdgeS000G030082F02LogDown_exact q11EdgeS000G030082F02LogUp_exact q11EdgeS000G030082F02LogY_exact q11EdgeS000G030082F02LogH0_exact q11EdgeS000G030082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F02LogDown = N3.frac (206690183541) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G030082F02LogUp = N3.frac (826760734165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082F02LogY = N3.frac (-68187723403) (481568090485) := rfl
  have hBridge7 : q11EdgeS000G030082F02LogH0 = N3.frac (467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412) (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125) := rfl
  have hBridge8 : q11EdgeS000G030082F02LogP6 = N3.frac (10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041) (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206690183541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206690183540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481568090485 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481568090484 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68187723403 : Int) * 1 < (0 : Int) * 481568090485 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68187723402 rfl
  have hBridge16 : q11EdgeS000G030082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082F02LogY) = N3.frac (68187723403) (481568090485) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68187723403) (481568090485))
  have hInt18 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68187723403 : Int) * (467991758216355559749404796009236509083887870167494005374282467783154351650055270600917899066119688130735970713183760412 : Int) * (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 : Int) = (-31911292564140505538893654224159457314621443014847856520122168402789987513169765441397707299432441302751246473813282900484877322036 : Int) * 481568090485 * 464847239012062483417340343910064657971450430588607281860470430941629319952022318058529016591885504115047392890205078125 := rfl
  have hBridge22 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0) = N3.frac (-31911292564140505538893654224159457314621443014847856520122168402789987513169765441397707299432441302751246473813282900484877322036) (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31911292564140505538893654224159457314621443014847856520122168402789987513169765441397707299432441302751246473813282900484877322036 : Int) * (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 : Int) = (-63822585128281011077787308448318914629242886029695713040244336805579975026339530882795414598864882605502492947626565800969754644072 : Int) * 1 * 223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) = N3.frac (-63822585128281011077787308448318914629242886029695713040244336805579975026339530882795414598864882605502492947626565800969754644072) (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74911781886526441704438694647862681822138914322575955644905851762194330289568579927247550423966522011120525173167192862158965037942019571549044189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68187723403 : Int) * (10103556856195701484527029378316694286185308198994550154358110553631017564482897771386233810260450208715231318531114077844375249041 : Int) * (74911781886526441704438694647862681822138914322575955644905851762194330289568579927247550423966522011120525173167192862158965037942019571549044189453125 : Int) = (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523 : Int) * 481568090485 * 155558026718673985948449805847527243730140427521802468882088209695084964179109899703651977994836229044214607505914912721460079234140869140625 := rfl
  have hBridge32 : ((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) = N3.frac (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523) (74911781886526441704438694647862681822138914322575955644905851762194330289568579927247550423966522011120525173167192862158965037942019571549044189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481568090485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68187723403 : Int) * (-68187723403 : Int) * (231907825773369147535225 : Int) = (4649565622884033900409 : Int) * 481568090485 * 481568090485 := rfl
  have hBridge37 : (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) = N3.frac (4649565622884033900409) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082F02LogY ^ 2) = (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogY) := pow_two q11EdgeS000G030082F02LogY
  have hBridge39 : (q11EdgeS000G030082F02LogY ^ 2) = N3.frac (4649565622884033900409) (231907825773369147535225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231907825773369147535225 - (4649565622884033900409 : Int) * 1) * (231907825773369147535225 : Int) = (227258260150485113634816 : Int) * 1 * 231907825773369147535225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2)) = N3.frac (227258260150485113634816) (231907825773369147535225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74911781886526441704438694647862681822138914322575955644905851762194330289568579927247550423966522011120525173167192862158965037942019571549044189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231907825773369147535225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73409860833853722278520355333799464676862606777361754496870091417225608058741370408961818115828341373019351447155167828854731543710424209817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227258260150485113634816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523 : Int) * 231907825773369147535225 * (73409860833853722278520355333799464676862606777361754496870091417225608058741370408961818115828341373019351447155167828854731543710424209817600000000000 : Int) = (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523 : Int) * 74911781886526441704438694647862681822138914322575955644905851762194330289568579927247550423966522011120525173167192862158965037942019571549044189453125 * (227258260150485113634816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))) = N3.frac (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523) (73409860833853722278520355333799464676862606777361754496870091417225608058741370408961818115828341373019351447155167828854731543710424209817600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73409860833853722278520355333799464676862606777361754496870091417225608058741370408961818115828341373019351447155167828854731543710424209817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523 : Int) * (36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 : Int) = (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523 : Int) * 1 * 73409860833853722278520355333799464676862606777361754496870091417225608058741370408961818115828341373019351447155167828854731543710424209817600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2)))) = N3.frac (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523) (36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G030082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G030082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G030082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826760734165 : Int) * 274877906944 - (206690183541 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G030082F02LogUp - q11EdgeS000G030082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826760734164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206690183541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (826760734164 : Int) = (1 : Int) * 1099511627776 * (206690183541 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082F02LogUp - q11EdgeS000G030082F02LogDown) / q11EdgeS000G030082F02LogDown) = N3.frac (1) (826760734164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (565255928420673661544606736070255878011842072185685509625899703912637182052308552149005999491878228572249006143094792282181432886570266415595520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-63822585128281011077787308448318914629242886029695713040244336805579975026339530882795414598864882605502492947626565800969754644072 : Int) * 36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 - (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523 : Int) * 223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625) * (565255928420673661544606736070255878011842072185685509625899703912637182052308552149005999491878228572249006143094792282181432886570266415595520000000000 : Int) = (-161157885061269301788078431753479407610499493836744589329782262279055525863729762860854715683836767936451581728817111242416683434394805799885977062113907 : Int) * 223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 * 36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) = N3.frac (-161157885061269301788078431753479407610499493836744589329782262279055525863729762860854715683836767936451581728817111242416683434394805799885977062113907) (565255928420673661544606736070255878011842072185685509625899703912637182052308552149005999491878228572249006143094792282181432886570266415595520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (565255928420673661544606736070255878011842072185685509625899703912637182052308552149005999491878228572249006143094792282181432886570266415595520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5520077425983141226021550156936092558709395236188335054940426796021847480979575704580136713787873325900869200616160080880678055532912757964800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-161157885061269301788078431753479407610499493836744589329782262279055525863729762860854715683836767936451581728817111242416683434394805799885977062113907 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 565255928420673661544606736070255878011842072185685509625899703912637182052308552149005999491878228572249006143094792282181432886570266415595520000000000) * (5520077425983141226021550156936092558709395236188335054940426796021847480979575704580136713787873325900869200616160080880678055532912757964800000000000000000000 : Int) = (17557323050162614628008331763602705819173550900254850849523969943349417263394953382838592603825191314718193749829063934519650146934272699767800517002127712925733 : Int) * 565255928420673661544606736070255878011842072185685509625899703912637182052308552149005999491878228572249006143094792282181432886570266415595520000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) + ((q11EdgeS000G030082F02LogK : Rat) * L2.lo)) = N3.frac (17557323050162614628008331763602705819173550900254850849523969943349417263394953382838592603825191314718193749829063934519650146934272699767800517002127712925733) (5520077425983141226021550156936092558709395236188335054940426796021847480979575704580136713787873325900869200616160080880678055532912757964800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2826279642103368307723033680351279390059210360928427548129498519563185910261542760745029997459391142861245030715473961410907164432851332077977600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-63822585128281011077787308448318914629242886029695713040244336805579975026339530882795414598864882605502492947626565800969754644072 : Int) * 36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 + (688938540296756739664485563525913795723714319475348468629781797440687023008394549959209638935926362222127813141162594989491669960946949006523 : Int) * 223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625) * (2826279642103368307723033680351279390059210360928427548129498519563185910261542760745029997459391142861245030715473961410907164432851332077977600000000000 : Int) = (-805789425200249973734691620859066261269506744642270941449707647226291232512783012760980817725465555286125248861877872988344377543592311825444055163564993 : Int) * 223855597258263328020795566754123035912196017504386643321112923632365492103984499521549150988119184762434982749413624732706494140625 * 36704930416926861139260177666899732338431303388680877248435045708612804029370685204480909057914170686509675723577583914427365771855212104908800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) = N3.frac (-805789425200249973734691620859066261269506744642270941449707647226291232512783012760980817725465555286125248861877872988344377543592311825444055163564993) (2826279642103368307723033680351279390059210360928427548129498519563185910261542760745029997459391142861245030715473961410907164432851332077977600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2826279642103368307723033680351279390059210360928427548129498519563185910261542760745029997459391142861245030715473961410907164432851332077977600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826760734164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (314031071344818700858114853372364376673245595658714172014388724395909545584615862305003333051043460317916114523941551267878573825872370230886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-805789425200249973734691620859066261269506744642270941449707647226291232512783012760980817725465555286125248861877872988344377543592311825444055163564993 : Int) * 826760734164 + (1 : Int) * 2826279642103368307723033680351279390059210360928427548129498519563185910261542760745029997459391142861245030715473961410907164432851332077977600000000000) * (314031071344818700858114853372364376673245595658714172014388724395909545584615862305003333051043460317916114523941551267878573825872370230886400000000000 : Int) = (-89532158355203497340693819301533609329358233528191836784200490513695214740107167219089499389057266636433457090093160295402192791202586298076183907062777 : Int) * 2826279642103368307723033680351279390059210360928427548129498519563185910261542760745029997459391142861245030715473961410907164432851332077977600000000000 * 826760734164 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) + ((q11EdgeS000G030082F02LogUp - q11EdgeS000G030082F02LogDown) / q11EdgeS000G030082F02LogDown)) = N3.frac (-89532158355203497340693819301533609329358233528191836784200490513695214740107167219089499389057266636433457090093160295402192791202586298076183907062777) (314031071344818700858114853372364376673245595658714172014388724395909545584615862305003333051043460317916114523941551267878573825872370230886400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (314031071344818700858114853372364376673245595658714172014388724395909545584615862305003333051043460317916114523941551267878573825872370230886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (613341936220349025113505572992899173189932804020926117215602977335760831219952856064459634865319258433429911179573342320075339503656973107200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-89532158355203497340693819301533609329358233528191836784200490513695214740107167219089499389057266636433457090093160295402192791202586298076183907062777 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 314031071344818700858114853372364376673245595658714172014388724395909545584615862305003333051043460317916114523941551267878573825872370230886400000000000) * (613341936220349025113505572992899173189932804020926117215602977335760831219952856064459634865319258433429911179573342320075339503656973107200000000000000000000 : Int) = (1950813672264056797402028004823935932084146396866804784613210841920912429092132798164853174181309485002994172034076563312029249660389701476760553531740058089923 : Int) * 314031071344818700858114853372364376673245595658714172014388724395909545584615862305003333051043460317916114523941551267878573825872370230886400000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) + ((q11EdgeS000G030082F02LogUp - q11EdgeS000G030082F02LogDown) / q11EdgeS000G030082F02LogDown)) + ((q11EdgeS000G030082F02LogK : Rat) * L2.hi)) = N3.frac (1950813672264056797402028004823935932084146396866804784613210841920912429092132798164853174181309485002994172034076563312029249660389701476760553531740058089923) (613341936220349025113505572992899173189932804020926117215602977335760831219952856064459634865319258433429911179573342320075339503656973107200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5520077425983141226021550156936092558709395236188335054940426796021847480979575704580136713787873325900869200616160080880678055532912757964800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497139506668 : Int) * 5520077425983141226021550156936092558709395236188335054940426796021847480979575704580136713787873325900869200616160080880678055532912757964800000000000000000000 ≤ (17557323050162614628008331763602705819173550900254850849523969943349417263394953382838592603825191314718193749829063934519650146934272699767800517002127712925733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535919087652978124951196229018178324897876029541785572604716233568641049160841976632350058576613681909821518506175614035721978268523970977405294412726227959808 rfl
  have hInt115 : (17557323050162614628008331763602705819173550900254850849523969943349417263394953382838592603825191314718193749829063934519650146934272699767800517002127712925733 : Int) * 1099511627776 < ((3497139506668 : Int)+1) * 5520077425983141226021550156936092558709395236188335054940426796021847480979575704580136713787873325900869200616160080880678055532912757964800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3984158338330163101070353927917914233811519206646549482335710562453206431818733727947786655211259643991047682109984466844956077264388786987394705587273772040191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) + ((q11EdgeS000G030082F02LogK : Rat) * L2.lo))) = N3.frac (3497139506668) 1099511627776 := root129_rdn_cert (3497139506668 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (613341936220349025113505572992899173189932804020926117215602977335760831219952856064459634865319258433429911179573342320075339503656973107200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497139506711 : Int)-1) * 613341936220349025113505572992899173189932804020926117215602977335760831219952856064459634865319258433429911179573342320075339503656973107200000000000000000000 < (1950813672264056797402028004823935932084146396866804784613210841920912429092132798164853174181309485002994172034076563312029249660389701476760553531740058089923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541601059346978172280064110767125630717168913367096479163900231155612219075379700522739286322295371136666478726962373964252688054563299758296952156035112501247 rfl
  have hInt119 : (1950813672264056797402028004823935932084146396866804784613210841920912429092132798164853174181309485002994172034076563312029249660389701476760553531740058089923 : Int) * 1099511627776 ≤ (3497139506711 : Int) * 613341936220349025113505572992899173189932804020926117215602977335760831219952856064459634865319258433429911179573342320075339503656973107200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71740876873370852833441462225773542472763890653829638051702746180148612144573155541720348543023887296763432452610968355822651449093673348903047843964887498752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) + ((q11EdgeS000G030082F02LogUp - q11EdgeS000G030082F02LogDown) / q11EdgeS000G030082F02LogDown)) + ((q11EdgeS000G030082F02LogK : Rat) * L2.hi))) = N3.frac (3497139506711) 1099511627776 := root129_rup_cert (3497139506711 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082F02LogPositive.lo = N3.frac (874284876667) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G030082F02LogPositive.hi = N3.frac (3497139506711) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497139506668 : Int) * 274877906944 = (874284876667 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) + ((q11EdgeS000G030082F02LogK : Rat) * L2.lo))) = q11EdgeS000G030082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497139506711 : Int) * 1099511627776 = (3497139506711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082F02LogY * q11EdgeS000G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082F02LogY) * q11EdgeS000G030082F02LogP6) / ((1 : Rat) - (q11EdgeS000G030082F02LogY ^ 2))))) + ((q11EdgeS000G030082F02LogUp - q11EdgeS000G030082F02LogDown) / q11EdgeS000G030082F02LogDown)) + ((q11EdgeS000G030082F02LogK : Rat) * L2.hi))) = q11EdgeS000G030082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082F02LogValue : QI := ⟨((874284876667 : Rat) / 274877906944), ((3497139506711 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082F02LogValue_exact : logI q11EdgeS000G030082F02LogArgument = q11EdgeS000G030082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082F02LogArgument q11EdgeS000G030082F02LogK q11EdgeS000G030082F02LogPositive q11EdgeS000G030082F02LogValue q11EdgeS000G030082F02LogK_exact q11EdgeS000G030082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F02LogArgument = N3.frac (1541648411690197932234899125605310755401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (1541648411690197932234899125605310755401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541648411690197932234899125605310755400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F02LogPositive.lo = N3.frac (874284876667) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G030082F02LogPositive.hi = N3.frac (3497139506711) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082F02LogValue.lo = N3.frac (874284876667) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G030082F02LogValue.hi = N3.frac (3497139506711) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (874284876667 : Int) * 274877906944 = (874284876667 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G030082F02LogPositive.lo = q11EdgeS000G030082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497139506711 : Int) * 1099511627776 = (3497139506711 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082F02LogPositive.hi = q11EdgeS000G030082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082F02AtanMagnitude : Rat := ((39261491030616923549 : Rat) / 428641742000000000)
def q11EdgeS000G030082F02AtanReduced : Rat := ((428641742000000000 : Rat) / 39261491030616923549)
def q11EdgeS000G030082F02AtanRatio : Rat := ((428641742000000000 : Rat) / 39261491030616923549)
def q11EdgeS000G030082F02AtanDown : Rat := ((1500505225 : Rat) / 137438953472)
def q11EdgeS000G030082F02AtanUp : Rat := ((12004041801 : Rat) / 1099511627776)
def q11EdgeS000G030082F02AtanIndex : Nat := 0
theorem q11EdgeS000G030082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082F02AtanArgument = q11EdgeS000G030082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082F02AtanArgument = N3.frac (39261491030616923549) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (39261491030616923549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39261491030616923549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082F02AtanMagnitude = N3.frac (39261491030616923549) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39261491030616923549 : Int) * 428641742000000000 = (39261491030616923549 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082F02AtanArgument = q11EdgeS000G030082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082F02AtanMagnitude = q11EdgeS000G030082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G030082F02AtanMagnitude = N3.frac (39261491030616923549) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (39261491030616923549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38832849288616923548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (39261491030616923549 : Int) = (428641742000000000 : Int) * 1 * (39261491030616923549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082F02AtanMagnitude) = N3.frac (428641742000000000) (39261491030616923549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082F02AtanReduced = N3.frac (428641742000000000) (39261491030616923549) := rfl
  have hInt14 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 39261491030616923549 = (428641742000000000 : Int) * 39261491030616923549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082F02AtanMagnitude) = q11EdgeS000G030082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082F02AtanIndex_exact : atIdx q11EdgeS000G030082F02AtanReduced = q11EdgeS000G030082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G030082F02AtanReduced = N3.frac (428641742000000000) (39261491030616923549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (39261491030616923549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39261491030616923548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 39261491030616923549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35832357094616923548 rfl
  have hBridge13 : q11EdgeS000G030082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082F02AtanIndex]
theorem q11EdgeS000G030082F02AtanRatio_exact : (q11EdgeS000G030082F02AtanReduced - (q11EdgeS000G030082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082F02AtanReduced * ((q11EdgeS000G030082F02AtanIndex : Rat) / 4)) = q11EdgeS000G030082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G030082F02AtanReduced = N3.frac (428641742000000000) (39261491030616923549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 39261491030616923549) * (39261491030616923549 : Int) = (428641742000000000 : Int) * 39261491030616923549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082F02AtanReduced - ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (39261491030616923549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 39261491030616923549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082F02AtanReduced * ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082F02AtanReduced * ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (39261491030616923549 : Int) = (428641742000000000 : Int) * 39261491030616923549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F02AtanReduced - ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F02AtanReduced * ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (39261491030616923549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082F02AtanRatio = N3.frac (428641742000000000) (39261491030616923549) := rfl
  have hInt35 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39261491030616923549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 39261491030616923549 = (428641742000000000 : Int) * 39261491030616923549 := rfl
  have hBridge38 : ((q11EdgeS000G030082F02AtanReduced - ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F02AtanReduced * ((q11EdgeS000G030082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082F02AtanDown_exact : rdn q11EdgeS000G030082F02AtanRatio = q11EdgeS000G030082F02AtanDown := by
  have hBridge1 : q11EdgeS000G030082F02AtanRatio = N3.frac (428641742000000000) (39261491030616923549) := rfl
  have hInt2 : 0 < (39261491030616923549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12004041800 : Int) * 39261491030616923549 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17309595722399651800 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((12004041800 : Int)+1) * 39261491030616923549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21951895308217271748 rfl
  have hBridge5 : (rdn q11EdgeS000G030082F02AtanRatio) = N3.frac (12004041800) 1099511627776 := root129_rdn_cert (12004041800 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12004041800 : Int) * 137438953472 = (1500505225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082F02AtanRatio) = q11EdgeS000G030082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082F02AtanUp_exact : rup q11EdgeS000G030082F02AtanRatio = q11EdgeS000G030082F02AtanUp := by
  have hBridge1 : q11EdgeS000G030082F02AtanRatio = N3.frac (428641742000000000) (39261491030616923549) := rfl
  have hInt2 : 0 < (39261491030616923549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12004041801 : Int)-1) * 39261491030616923549 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17309595722399651799 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (12004041801 : Int) * 39261491030616923549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21951895308217271749 rfl
  have hBridge5 : (rup q11EdgeS000G030082F02AtanRatio) = N3.frac (12004041801) 1099511627776 := root129_rup_cert (12004041801 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F02AtanUp = N3.frac (12004041801) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12004041801 : Int) * 1099511627776 = (12004041801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082F02AtanRatio) = q11EdgeS000G030082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082F02AtanH0 : Rat := ((1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS000G030082F02AtanH1 : Rat := ((29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS000G030082F02AtanH2 : Rat := ((4670413129920707543369862320567848003956677015271242796018806968679797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G030082F02AtanH3 : Rat := ((35321105908963599534952409772949662346239708319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G030082F02AtanH4 : Rat := ((207763861602892118696999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G030082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F02AtanP1 : Rat := ((2251515930252300625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G030082F02AtanP2 : Rat := ((5069323984179882652736568105375390625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G030082F02AtanP3 : Rat := ((11413663705991067387703115688494704715501433164306640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G030082F02AtanP4 : Rat := ((25698045656581399147678413629613358790252114016178167547722949371337890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G030082F02AtanP5 : Rat := ((57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G030082F02AtanP6 : Rat := ((130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G030082F02AtanH6_exact : hsum (-q11EdgeS000G030082F02AtanDown ^ 2) 6 0 = q11EdgeS000G030082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge8 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (-2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082F02AtanH5_exact : hsum (-q11EdgeS000G030082F02AtanDown ^ 2) 5 1 = q11EdgeS000G030082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge8 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (-2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2251515930252300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH6)) = q11EdgeS000G030082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F02AtanDown ^ 2) 5 0 q11EdgeS000G030082F02AtanH6 q11EdgeS000G030082F02AtanH5 q11EdgeS000G030082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc3d6bc2a0f065ee : q11EdgeS000G030082F02AtanH4 = N3.frac (207763861602892118696999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanH4_exact : hsum (-q11EdgeS000G030082F02AtanDown ^ 2) 4 2 = q11EdgeS000G030082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge8 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (-2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F02AtanH4 = N3.frac (207763861602892118696999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fc3d6bc2a0f065ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2251515930252300625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-2251515930252300625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH5) = N3.frac (-2251515930252300625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-2251515930252300625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207763861602892118696999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH5)) = N3.frac (207763861602892118696999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207763861602892118696999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207763861602892118696999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH5)) = q11EdgeS000G030082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F02AtanDown ^ 2) 4 1 q11EdgeS000G030082F02AtanH5 q11EdgeS000G030082F02AtanH4 q11EdgeS000G030082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40fb051ea4c586f3 : q11EdgeS000G030082F02AtanH3 = N3.frac (35321105908963599534952409772949662346239708319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanH3_exact : hsum (-q11EdgeS000G030082F02AtanDown ^ 2) 3 3 = q11EdgeS000G030082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge8 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (-2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F02AtanH3 = N3.frac (35321105908963599534952409772949662346239708319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_40fb051ea4c586f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F02AtanH4 = N3.frac (207763861602892118696999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fc3d6bc2a0f065ee
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2251515930252300625 : Int) * (207763861602892118696999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-467783644129645891452567275048897033324375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH4) = N3.frac (-467783644129645891452567275048897033324375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-467783644129645891452567275048897033324375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35321105908963599534952409772949662346239708319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH4)) = N3.frac (35321105908963599534952409772949662346239708319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35321105908963599534952409772949662346239708319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35321105908963599534952409772949662346239708319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH4)) = q11EdgeS000G030082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F02AtanDown ^ 2) 3 2 q11EdgeS000G030082F02AtanH4 q11EdgeS000G030082F02AtanH3 q11EdgeS000G030082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a55e00f267763d0b : q11EdgeS000G030082F02AtanH2 = N3.frac (4670413129920707543369862320567848003956677015271242796018806968679797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanH2_exact : hsum (-q11EdgeS000G030082F02AtanDown ^ 2) 2 4 = q11EdgeS000G030082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge8 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (-2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F02AtanH2 = N3.frac (4670413129920707543369862320567848003956677015271242796018806968679797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a55e00f267763d0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F02AtanH3 = N3.frac (35321105908963599534952409772949662346239708319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_40fb051ea4c586f3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2251515930252300625 : Int) * (35321105908963599534952409772949662346239708319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-79526032628160211239608651660602050191651186782277266478701399375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH3) = N3.frac (-79526032628160211239608651660602050191651186782277266478701399375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-79526032628160211239608651660602050191651186782277266478701399375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670413129920707543369862320567848003956677015271242796018806968679797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH3)) = N3.frac (4670413129920707543369862320567848003956677015271242796018806968679797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670413129920707543369862320567848003956677015271242796018806968679797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670413129920707543369862320567848003956677015271242796018806968679797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH3)) = q11EdgeS000G030082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F02AtanDown ^ 2) 2 3 q11EdgeS000G030082F02AtanH3 q11EdgeS000G030082F02AtanH2 q11EdgeS000G030082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ed9210e3b0dc018d : q11EdgeS000G030082F02AtanH1 = N3.frac (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanH1_exact : hsum (-q11EdgeS000G030082F02AtanDown ^ 2) 1 5 = q11EdgeS000G030082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge8 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (-2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F02AtanH1 = N3.frac (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ed9210e3b0dc018d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F02AtanH2 = N3.frac (4670413129920707543369862320567848003956677015271242796018806968679797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a55e00f267763d0b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2251515930252300625 : Int) * (4670413129920707543369862320567848003956677015271242796018806968679797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-2103101912575196164491122322059941459274075947210265702002030714307973304923695641594625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH2) = N3.frac (-2103101912575196164491122322059941459274075947210265702002030714307973304923695641594625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-2103101912575196164491122322059941459274075947210265702002030714307973304923695641594625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH2)) = N3.frac (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH2)) = q11EdgeS000G030082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F02AtanDown ^ 2) 1 4 q11EdgeS000G030082F02AtanH2 q11EdgeS000G030082F02AtanH1 q11EdgeS000G030082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9a18c2dfac298d22 : q11EdgeS000G030082F02AtanH0 = N3.frac (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanH0_exact : hsum (-q11EdgeS000G030082F02AtanDown ^ 2) 0 6 = q11EdgeS000G030082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge8 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (-2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F02AtanH0 = N3.frac (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9a18c2dfac298d22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F02AtanH1 = N3.frac (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ed9210e3b0dc018d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2251515930252300625 : Int) * (29407603806416567674336193504088337258721300857604744352857275706839572042028249999881204991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-66211688440695095154802270884607229546425967856805914461222410273542417603642175185691284887458284574982419375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH1) = N3.frac (-66211688440695095154802270884607229546425967856805914461222410273542417603642175185691284887458284574982419375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-66211688440695095154802270884607229546425967856805914461222410273542417603642175185691284887458284574982419375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH1)) = N3.frac (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F02AtanDown ^ 2)) * q11EdgeS000G030082F02AtanH1)) = q11EdgeS000G030082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F02AtanDown ^ 2) 0 5 q11EdgeS000G030082F02AtanH1 q11EdgeS000G030082F02AtanH0 q11EdgeS000G030082F02AtanH1_exact hBridge33
theorem q11EdgeS000G030082F02AtanP0_exact : (q11EdgeS000G030082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b67ebb473f917d8c : q11EdgeS000G030082F02AtanP1 = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanP1_exact : (q11EdgeS000G030082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G030082F02AtanP1 = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b67ebb473f917d8c
  have hBridge2 : q11EdgeS000G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge10 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2251515930252300625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02AtanP0 * (q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2251515930252300625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2251515930252300625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F02AtanP0 * (q11EdgeS000G030082F02AtanDown ^ 2)) = q11EdgeS000G030082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02AtanDown ^ 2) 0 q11EdgeS000G030082F02AtanP0 q11EdgeS000G030082F02AtanP1 q11EdgeS000G030082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_350ea02416f41df0 : q11EdgeS000G030082F02AtanP2 = N3.frac (5069323984179882652736568105375390625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanP2_exact : (q11EdgeS000G030082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G030082F02AtanP2 = N3.frac (5069323984179882652736568105375390625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_350ea02416f41df0
  have hBridge2 : q11EdgeS000G030082F02AtanP1 = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b67ebb473f917d8c
  have hBridge3 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge10 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2251515930252300625 : Int) * (2251515930252300625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5069323984179882652736568105375390625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02AtanP1 * (q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (5069323984179882652736568105375390625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5069323984179882652736568105375390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5069323984179882652736568105375390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F02AtanP1 * (q11EdgeS000G030082F02AtanDown ^ 2)) = q11EdgeS000G030082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02AtanDown ^ 2) 1 q11EdgeS000G030082F02AtanP1 q11EdgeS000G030082F02AtanP2 q11EdgeS000G030082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_54de883ee895bff7 : q11EdgeS000G030082F02AtanP3 = N3.frac (11413663705991067387703115688494704715501433164306640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanP3_exact : (q11EdgeS000G030082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G030082F02AtanP3 = N3.frac (11413663705991067387703115688494704715501433164306640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_54de883ee895bff7
  have hBridge2 : q11EdgeS000G030082F02AtanP2 = N3.frac (5069323984179882652736568105375390625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_350ea02416f41df0
  have hBridge3 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge10 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5069323984179882652736568105375390625 : Int) * (2251515930252300625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11413663705991067387703115688494704715501433164306640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02AtanP2 * (q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (11413663705991067387703115688494704715501433164306640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11413663705991067387703115688494704715501433164306640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11413663705991067387703115688494704715501433164306640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F02AtanP2 * (q11EdgeS000G030082F02AtanDown ^ 2)) = q11EdgeS000G030082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02AtanDown ^ 2) 2 q11EdgeS000G030082F02AtanP2 q11EdgeS000G030082F02AtanP3 q11EdgeS000G030082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_059861a93bd76609 : q11EdgeS000G030082F02AtanP4 = N3.frac (25698045656581399147678413629613358790252114016178167547722949371337890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanP4_exact : (q11EdgeS000G030082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G030082F02AtanP4 = N3.frac (25698045656581399147678413629613358790252114016178167547722949371337890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_059861a93bd76609
  have hBridge2 : q11EdgeS000G030082F02AtanP3 = N3.frac (11413663705991067387703115688494704715501433164306640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_54de883ee895bff7
  have hBridge3 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge10 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11413663705991067387703115688494704715501433164306640625 : Int) * (2251515930252300625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (25698045656581399147678413629613358790252114016178167547722949371337890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02AtanP3 * (q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (25698045656581399147678413629613358790252114016178167547722949371337890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25698045656581399147678413629613358790252114016178167547722949371337890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (25698045656581399147678413629613358790252114016178167547722949371337890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F02AtanP3 * (q11EdgeS000G030082F02AtanDown ^ 2)) = q11EdgeS000G030082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02AtanDown ^ 2) 3 q11EdgeS000G030082F02AtanP3 q11EdgeS000G030082F02AtanP4 q11EdgeS000G030082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08167c8724da698e : q11EdgeS000G030082F02AtanP5 = N3.frac (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanP5_exact : (q11EdgeS000G030082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G030082F02AtanP5 = N3.frac (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_08167c8724da698e
  have hBridge2 : q11EdgeS000G030082F02AtanP4 = N3.frac (25698045656581399147678413629613358790252114016178167547722949371337890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_059861a93bd76609
  have hBridge3 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge10 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25698045656581399147678413629613358790252114016178167547722949371337890625 : Int) * (2251515930252300625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02AtanP4 * (q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F02AtanP4 * (q11EdgeS000G030082F02AtanDown ^ 2)) = q11EdgeS000G030082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02AtanDown ^ 2) 4 q11EdgeS000G030082F02AtanP4 q11EdgeS000G030082F02AtanP5 q11EdgeS000G030082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c7562f0cb78ab648 : q11EdgeS000G030082F02AtanP6 = N3.frac (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanP6_exact : (q11EdgeS000G030082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G030082F02AtanP6 = N3.frac (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c7562f0cb78ab648
  have hBridge2 : q11EdgeS000G030082F02AtanP5 = N3.frac (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_08167c8724da698e
  have hBridge3 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1500505225 : Int) * (1500505225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2251515930252300625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F02AtanDown ^ 2) = (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanDown) := pow_two q11EdgeS000G030082F02AtanDown
  have hBridge10 : (q11EdgeS000G030082F02AtanDown ^ 2) = N3.frac (2251515930252300625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57859559172143962503120393172537328114818132354731274225760267519795963608017063140869140625 : Int) * (2251515930252300625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F02AtanP5 * (q11EdgeS000G030082F02AtanDown ^ 2)) = N3.frac (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F02AtanP5 * (q11EdgeS000G030082F02AtanDown ^ 2)) = q11EdgeS000G030082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F02AtanDown ^ 2) 5 q11EdgeS000G030082F02AtanP5 q11EdgeS000G030082F02AtanP6 q11EdgeS000G030082F02AtanP5_exact hBridge19
def q11EdgeS000G030082F02AtanSeries : QI := ⟨((614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Rat) / (9009 * 2 ^ 481)), ((614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G030082F02AtanShifted : QI := ⟨((614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Rat) / (9009 * 2 ^ 481)), ((614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G030082F02AtanPositive : QI := ⟨((8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G030082F02AtanValue : QI := ⟨((1715105261281 : Rat) / 1099511627776), ((1715105261283 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9854e0af2486cdcc : q11EdgeS000G030082F02AtanSeries.lo = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_614a454c9c0d7726 : q11EdgeS000G030082F02AtanSeries.hi = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanSeries_exact : atser q11EdgeS000G030082F02AtanRatio = q11EdgeS000G030082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082F02AtanRatio q11EdgeS000G030082F02AtanDown q11EdgeS000G030082F02AtanUp q11EdgeS000G030082F02AtanH0 q11EdgeS000G030082F02AtanP6 q11EdgeS000G030082F02AtanSeries
    q11EdgeS000G030082F02AtanDown_exact q11EdgeS000G030082F02AtanUp_exact q11EdgeS000G030082F02AtanH0_exact q11EdgeS000G030082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F02AtanDown = N3.frac (1500505225) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G030082F02AtanUp = N3.frac (12004041801) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082F02AtanH0 = N3.frac (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9a18c2dfac298d22
  have hBridge7 : q11EdgeS000G030082F02AtanP6 = N3.frac (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c7562f0cb78ab648
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1500505225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1500505225 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1500505225 : Int) * (1666534758410520126078513092589926206181113932579052040575295084300071012492526176776845956336892725985383098469457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (2500644112639098144148467655662093054739188752155165312430142279909072022116075801702931016503629395605560612880109731412825 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanH0) = N3.frac (2500644112639098144148467655662093054739188752155165312430142279909072022116075801702931016503629395605560612880109731412825) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1500505225 : Int) * (130271719193457746770454644265344872417826794768724561342929080876087909008562414864262664203703403472900390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (195473395319516134845794069345666267489907488695473870880898102659017485026672473242443793410077421261370182037353515625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanP6) = N3.frac (195473395319516134845794069345666267489907488695473870880898102659017485026672473242443793410077421261370182037353515625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195473395319516134845794069345666267489907488695473870880898102659017485026672473242443793410077421261370182037353515625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (195473395319516134845794069345666267489907488695473870880898102659017485026672473242443793410077421261370182037353515625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanP6) / (13 : Rat)) = N3.frac (195473395319516134845794069345666267489907488695473870880898102659017485026672473242443793410077421261370182037353515625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((2500644112639098144148467655662093054739188752155165312430142279909072022116075801702931016503629395605560612880109731412825 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (195473395319516134845794069345666267489907488695473870880898102659017485026672473242443793410077421261370182037353515625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanH0) - ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanP6) / (13 : Rat))) = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((2500644112639098144148467655662093054739188752155165312430142279909072022116075801702931016503629395605560612880109731412825 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (195473395319516134845794069345666267489907488695473870880898102659017485026672473242443793410077421261370182037353515625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (614065813041833506762137781683392796577957594383511428996870020272123099441895211066065398372675152677176023631989256839890388330908590664228990525 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanH0) + ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanP6) / (13 : Rat))) = N3.frac (614065813041833506762137781683392796577957594383511428996870020272123099441895211066065398372675152677176023631989256839890388330908590664228990525) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12004041801 : Int) * 137438953472 - (1500505225 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G030082F02AtanUp - q11EdgeS000G030082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((614065813041833506762137781683392796577957594383511428996870020272123099441895211066065398372675152677176023631989256839890388330908590664228990525 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanH0) + ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F02AtanUp - q11EdgeS000G030082F02AtanDown)) = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082F02AtanSeries.lo = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9854e0af2486cdcc
  have hBridge52 : q11EdgeS000G030082F02AtanSeries.hi = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_614a454c9c0d7726
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanH0) - ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanP6) / (13 : Rat))) = q11EdgeS000G030082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanH0) + ((q11EdgeS000G030082F02AtanDown * q11EdgeS000G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F02AtanUp - q11EdgeS000G030082F02AtanDown)) = q11EdgeS000G030082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_846a4d3b58bf953e : q11EdgeS000G030082F02AtanShifted.lo = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3be67d55279fe94 : q11EdgeS000G030082F02AtanShifted.hi = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanShifted_exact : atanS q11EdgeS000G030082F02AtanReduced = q11EdgeS000G030082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082F02AtanReduced q11EdgeS000G030082F02AtanRatio q11EdgeS000G030082F02AtanIndex q11EdgeS000G030082F02AtanSeries q11EdgeS000G030082F02AtanShifted
    q11EdgeS000G030082F02AtanIndex_exact q11EdgeS000G030082F02AtanRatio_exact q11EdgeS000G030082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F02AtanSeries.lo = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9854e0af2486cdcc
  have hBridge5 : q11EdgeS000G030082F02AtanSeries.hi = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_614a454c9c0d7726
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082F02AtanSeries.lo) = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082F02AtanSeries.hi) = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082F02AtanShifted.lo = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_846a4d3b58bf953e
  have hBridge17 : q11EdgeS000G030082F02AtanShifted.hi = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3be67d55279fe94
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082F02AtanSeries.lo) = q11EdgeS000G030082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082F02AtanSeries.hi) = q11EdgeS000G030082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3f79ba6b12d70cd9 : q11EdgeS000G030082F02AtanPositive.lo = N3.frac (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef41ecd0f830a6ba : q11EdgeS000G030082F02AtanPositive.hi = N3.frac (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F02AtanPositive_exact : atanP q11EdgeS000G030082F02AtanMagnitude = q11EdgeS000G030082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082F02AtanMagnitude q11EdgeS000G030082F02AtanReduced q11EdgeS000G030082F02AtanShifted q11EdgeS000G030082F02AtanPositive
    q11EdgeS000G030082F02AtanReduced_exact q11EdgeS000G030082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F02AtanMagnitude = N3.frac (39261491030616923549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (39261491030616923549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38832849288616923548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082F02AtanShifted.lo = N3.frac (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_846a4d3b58bf953e
  have hBridge24 : q11EdgeS000G030082F02AtanShifted.hi = N3.frac (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3be67d55279fe94
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (614065813092990460411974676034633876150325038524073577578370398436778921351413799711484163148031833738740835836183862755131419557496193992917970493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F02AtanShifted.hi) = N3.frac (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (614065813041833506762137510757266883728594698112931315903423279260343767515110170141295112974440905709128109604891590472584520071836286892256334275 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F02AtanShifted.lo) = N3.frac (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082F02AtanPositive.lo = N3.frac (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f79ba6b12d70cd9
  have hBridge46 : q11EdgeS000G030082F02AtanPositive.hi = N3.frac (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ef41ecd0f830a6ba
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F02AtanShifted.hi) = q11EdgeS000G030082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F02AtanShifted.lo) = q11EdgeS000G030082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082F02AtanValue_exact : atanI q11EdgeS000G030082F02AtanArgument = q11EdgeS000G030082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082F02AtanArgument q11EdgeS000G030082F02AtanMagnitude q11EdgeS000G030082F02AtanPositive q11EdgeS000G030082F02AtanValue
    q11EdgeS000G030082F02AtanMagnitude_exact q11EdgeS000G030082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F02AtanArgument = N3.frac (39261491030616923549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (39261491030616923549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39261491030616923549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F02AtanPositive.lo = N3.frac (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f79ba6b12d70cd9
  have hBridge10 : q11EdgeS000G030082F02AtanPositive.hi = N3.frac (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ef41ecd0f830a6ba
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715105261281 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1836678498556689751645384093200318964301452027325625732040849794229987914818136500783129234728175899569893843256330902520148414913303351545920057393967892858404864 rfl
  have hInt13 : (8367496524425604743998967728981724719815204300915164572494933235046048568847602521963213309658607502374459126559818291531754964893935471310769310920185654010669139 : Int) * 1099511627776 < ((1715105261281 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3527516884476447381479312532167157546411957523773908321397364517229548445927726168525311485352962552612662465961647053424883859885034234346636742606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G030082F02AtanPositive.lo) = N3.frac (1715105261281) 1099511627776 := root129_rdn_cert (1715105261281 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715105261283 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1836678528046694146845066719342499775003274056352754915159572958131014957269398550766729674548337111221760655905080851387837094635341615767801563411404597911093247 rfl
  have hInt17 : (8367496524430483451305932173349642231998097904701939075645857758003766693696655435634977568055124646839548076054779292352328362311994575253384108926905918600288173 : Int) * 1099511627776 ≤ (1715105261283 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3527516854986442986279629906024976735710135494746779138278641353328521403476464118541711045532801340960795653312897104557195180162995970124755236588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G030082F02AtanPositive.hi) = N3.frac (1715105261283) 1099511627776 := root129_rup_cert (1715105261283 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082F02AtanValue.lo = N3.frac (1715105261281) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082F02AtanValue.hi = N3.frac (1715105261283) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715105261281 : Int) * 1099511627776 = (1715105261281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082F02AtanPositive.lo) = q11EdgeS000G030082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715105261283 : Int) * 1099511627776 = (1715105261283 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082F02AtanPositive.hi) = q11EdgeS000G030082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082F02 : EV := ⟨⟨((3275476302469 : Rat) / 1099511627776), ((204717268911 : Rat) / 68719476736)⟩, ⟨((874284876667 : Rat) / 549755813888), ((3497139506711 : Rat) / 2199023255552)⟩, ⟨((1715105261281 : Rat) / 1099511627776), ((1715105261283 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082F02AtU_exact : edge q11EdgeS000G030082F02U q11EdgeS000G030082Y = q11EdgeS000G030082F02 := by
  refine q11Edge082_exact q11EdgeS000G030082F02U q11EdgeS000G030082Y q11EdgeS000G030082F02LogArgument q11EdgeS000G030082F02AtanArgument q11EdgeS000G030082F02LogValue q11EdgeS000G030082F02AtanValue q11EdgeS000G030082F02
    q11EdgeS000G030082F02LogArgument_exact q11EdgeS000G030082F02AtanArgument_exact q11EdgeS000G030082F02LogValue_exact q11EdgeS000G030082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F02U = N3.frac (39261491030616923549) (8004379534691005000) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (8004379534691005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8004379534691004999 rfl
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (39261491030616923549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39261491030616923549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082F02LogValue.lo = N3.frac (874284876667) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G030082F02LogValue.hi = N3.frac (3497139506711) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (874284876667 : Int) * (549755813888 : Int) = (874284876667 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.lo) = N3.frac (874284876667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497139506711 : Int) * (2199023255552 : Int) = (3497139506711 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.hi) = N3.frac (3497139506711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082F02AtanValue.lo = N3.frac (1715105261281) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082F02AtanValue.hi = N3.frac (1715105261283) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((874284876667 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324529062779 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.lo) - (1 : Rat)) = N3.frac (324529062779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39261491030616923549 : Int) * (324529062779 : Int) * (4400454185762504184367677440000 : Int) = (12741494887472224993533264482671 : Int) * 8004379534691005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.lo) - (1 : Rat))) = N3.frac (12741494887472224993533264482671) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (335400471475800623808512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1715105261281 : Int) * (335400471475800623808512 : Int) = (28016985781587385346875 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.lo) = N3.frac (28016985781587385346875) (335400471475800623808512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (335400471475800623808512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12741494887472224993533264482671 : Int) * 335400471475800623808512 + (28016985781587385346875 : Int) * 4400454185762504184367677440000) * (4400454185762504184367677440000 : Int) = (13109077740926651489284264482671 : Int) * 4400454185762504184367677440000 * 335400471475800623808512 := rfl
  have hBridge57 : ((q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.lo)) = N3.frac (13109077740926651489284264482671) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497139506711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298116251159 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298116251159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (39261491030616923549 : Int) * (1298116251159 : Int) * (17601816743050016737470709760000 : Int) = (50965979551577144088449585643291 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.hi) - (1 : Rat))) = N3.frac (50965979551577144088449585643291) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1715105261283 : Int) * (13751419330507825576148992 : Int) = (1148696417046422304665625 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.hi) = N3.frac (1148696417046422304665625) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50965979551577144088449585643291 : Int) * 13751419330507825576148992 + (1148696417046422304665625 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (52436310965396564638421585643291 : Int) * 17601816743050016737470709760000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.hi)) = N3.frac (52436310965396564638421585643291) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4400454185762504184367677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3275476302469 : Int) * 4400454185762504184367677440000 ≤ (13109077740926651489284264482671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2790124409215490556026154909696 rfl
  have hInt80 : (13109077740926651489284264482671 : Int) * 1099511627776 < ((3275476302469 : Int)+1) * 4400454185762504184367677440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1610329776547013628341522530303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.lo))) = N3.frac (3275476302469) 1099511627776 := root129_rdn_cert (3275476302469 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3275476302576 : Int)-1) * 17601816743050016737470709760000 < (52436310965396564638421585643291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497143406893639944113871650815 rfl
  have hInt84 : (52436310965396564638421585643291 : Int) * 1099511627776 ≤ (3275476302576 : Int) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14104673336156376793356838109184 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.hi))) = N3.frac (3275476302576) 1099511627776 := root129_rup_cert (3275476302576 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082F02.g.lo = N3.frac (3275476302469) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3275476302469 : Int) * 1099511627776 = (3275476302469 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.lo))) = q11EdgeS000G030082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082F02.g.hi = N3.frac (204717268911) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3275476302576 : Int) * 68719476736 = (204717268911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F02AtanValue.hi))) = q11EdgeS000G030082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082F02.l.lo = N3.frac (874284876667) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (874284876667 : Int) * 549755813888 = (874284876667 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.lo) = q11EdgeS000G030082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082F02.l.hi = N3.frac (3497139506711) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497139506711 : Int) * 2199023255552 = (3497139506711 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F02LogValue.hi) = q11EdgeS000G030082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082F02.a.lo = N3.frac (1715105261281) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715105261281 : Int) * 1099511627776 = (1715105261281 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082F02AtanValue.lo = q11EdgeS000G030082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082F02.a.hi = N3.frac (1715105261283) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715105261283 : Int) * 1099511627776 = (1715105261283 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082F02AtanValue.hi = q11EdgeS000G030082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082F02_exact : edge (q11EdgeS000G030082X + frequencyEdge 2) q11EdgeS000G030082Y = q11EdgeS000G030082F02 := by
  rw [q11EdgeS000G030082F02U_exact]
  exact q11EdgeS000G030082F02AtU_exact

end Li2Lean.P0.Q11Data
end
