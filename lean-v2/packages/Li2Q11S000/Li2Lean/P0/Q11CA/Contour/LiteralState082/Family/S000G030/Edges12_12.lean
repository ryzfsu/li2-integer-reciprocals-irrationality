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
def q11EdgeS000G030082F03U : Rat := ((47265870565307928549 : Rat) / 8004379534691005000)
def q11EdgeS000G030082F03LogArgument : Rat := ((2234246254039427235669699340361289245401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082F03AtanArgument : Rat := ((47265870565307928549 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082F03U_exact : q11EdgeS000G030082X + frequencyEdge 3 = q11EdgeS000G030082F03U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 2 + (7 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (47265870565307928549 : Int) * 8004379534691005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G030082X + frequencyEdge 3) = N3.frac (47265870565307928549) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082F03U = N3.frac (47265870565307928549) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (47265870565307928549 : Int) * 8004379534691005000 = (47265870565307928549 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X + frequencyEdge 3) = q11EdgeS000G030082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082F03LogArgument_exact : q11EdgeS000G030082F03U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082F03LogArgument := by
  have hBridge1 : q11EdgeS000G030082F03U = N3.frac (47265870565307928549) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47265870565307928549 : Int) * (47265870565307928549 : Int) * (64070091735380189716260827910025000000 : Int) = (2234062520296442441105699340361289245401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082F03U * q11EdgeS000G030082F03U) = N3.frac (2234062520296442441105699340361289245401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03U ^ 2) = (q11EdgeS000G030082F03U * q11EdgeS000G030082F03U) := pow_two q11EdgeS000G030082F03U
  have hBridge8 : (q11EdgeS000G030082F03U ^ 2) = N3.frac (2234062520296442441105699340361289245401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2234062520296442441105699340361289245401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (2234246254039427235669699340361289245401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082F03U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (2234246254039427235669699340361289245401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082F03LogArgument = N3.frac (2234246254039427235669699340361289245401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2234246254039427235669699340361289245401 : Int) * 64070091735380189716260827910025000000 = (2234246254039427235669699340361289245401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082F03U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082F03AtanArgument_exact : q11EdgeS000G030082F03U / q11EdgeS000G030082Y = q11EdgeS000G030082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G030082F03U = N3.frac (47265870565307928549) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47265870565307928549 : Int) * 1600875906938201 * (428641742000000000 : Int) = (47265870565307928549 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082F03U / q11EdgeS000G030082Y) = N3.frac (47265870565307928549) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082F03AtanArgument = N3.frac (47265870565307928549) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47265870565307928549 : Int) * 428641742000000000 = (47265870565307928549 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082F03U / q11EdgeS000G030082Y) = q11EdgeS000G030082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082F03LogK : Int := 5
def q11EdgeS000G030082F03LogDown : Rat := ((599094793367 : Rat) / 549755813888)
def q11EdgeS000G030082F03LogUp : Rat := ((1198189586735 : Rat) / 1099511627776)
def q11EdgeS000G030082F03LogY : Rat := ((49338979479 : Rat) / 1148850607255)
theorem q11EdgeS000G030082F03LogK_exact : logRed q11EdgeS000G030082F03LogArgument = q11EdgeS000G030082F03LogK := by
  have hBridge1 : q11EdgeS000G030082F03LogArgument = N3.frac (2234246254039427235669699340361289245401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14172533365566178740388168648107085399 : Int) * 2234246254039427235669699340361289245401 + (494223259630192141038289321193664363047 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082F03LogArgument.num = (2234246254039427235669699340361289245401 : Int) ∧ q11EdgeS000G030082F03LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-14172533365566178740388168648107085399) (494223259630192141038289321193664363047) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2234246254039427235669699340361289245401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2234246254039427235669699340361289245401 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2234246254039427235669699340361289245401 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2234246254039427235669699340361289245401 : Int) * 1 * (2050242935532166070920346493120800000000 : Int) = (2234246254039427235669699340361289245401 : Int) * 64070091735380189716260827910025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082F03LogArgument / pow2z (5 : Int)) = N3.frac (2234246254039427235669699340361289245401) (2050242935532166070920346493120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2234246254039427235669699340361289245401 : Int) * 3 ≤ (4 : Int) * 2050242935532166070920346493120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1498232980010382576672287951399332263797 rfl
  have hBridge42 : (q11EdgeS000G030082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2050242935532166070920346493120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050242935532166070920346493120799999999 rfl
  have hInt45 : (2 : Int) * 2050242935532166070920346493120800000000 ≤ (2234246254039427235669699340361289245401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2602252891053949565168405034842267736203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G030082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2234246254039427235669699340361289245401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G030082F03LogDown_exact : rdn (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK) = q11EdgeS000G030082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogArgument = N3.frac (2234246254039427235669699340361289245401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2050242935532166070920346493120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2234246254039427235669699340361289245401 : Int) * 1 * (2050242935532166070920346493120800000000 : Int) = (2234246254039427235669699340361289245401 : Int) * 64070091735380189716260827910025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK) = N3.frac (2234246254039427235669699340361289245401) (2050242935532166070920346493120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2050242935532166070920346493120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198189586734 : Int) * 2050242935532166070920346493120800000000 ≤ (2234246254039427235669699340361289245401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1731986293992591576657068209349031858176 rfl
  have hInt18 : (2234246254039427235669699340361289245401 : Int) * 1099511627776 < ((1198189586734 : Int)+1) * 2050242935532166070920346493120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318256641539574494263278283771768141823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK)) = N3.frac (1198189586734) 1099511627776 := root129_rdn_cert (1198189586734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F03LogDown = N3.frac (599094793367) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198189586734 : Int) * 549755813888 = (599094793367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK)) = q11EdgeS000G030082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F03LogUp_exact : rup (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK) = q11EdgeS000G030082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogArgument = N3.frac (2234246254039427235669699340361289245401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2050242935532166070920346493120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2234246254039427235669699340361289245401 : Int) * 1 * (2050242935532166070920346493120800000000 : Int) = (2234246254039427235669699340361289245401 : Int) * 64070091735380189716260827910025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK) = N3.frac (2234246254039427235669699340361289245401) (2050242935532166070920346493120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2050242935532166070920346493120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198189586735 : Int)-1) * 2050242935532166070920346493120800000000 < (2234246254039427235669699340361289245401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1731986293992591576657068209349031858175 rfl
  have hInt18 : (2234246254039427235669699340361289245401 : Int) * 1099511627776 ≤ (1198189586735 : Int) * 2050242935532166070920346493120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318256641539574494263278283771768141824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK)) = N3.frac (1198189586735) 1099511627776 := root129_rup_cert (1198189586735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082F03LogUp = N3.frac (1198189586735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198189586735 : Int) * 1099511627776 = (1198189586735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082F03LogArgument / pow2z q11EdgeS000G030082F03LogK)) = q11EdgeS000G030082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082F03LogY_exact : logCoordinate q11EdgeS000G030082F03LogDown = q11EdgeS000G030082F03LogY := by
  have hBridge1 : q11EdgeS000G030082F03LogDown = N3.frac (599094793367) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599094793367 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49338979479 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082F03LogDown - (1 : Rat)) = N3.frac (49338979479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599094793367 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148850607255 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082F03LogDown + (1 : Rat)) = N3.frac (1148850607255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49338979479 : Int) * 549755813888 * (1148850607255 : Int) = (49338979479 : Int) * 549755813888 * (1148850607255 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082F03LogDown - (1 : Rat)) / (q11EdgeS000G030082F03LogDown + (1 : Rat))) = N3.frac (49338979479) (1148850607255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082F03LogDown = ((q11EdgeS000G030082F03LogDown - (1 : Rat)) / (q11EdgeS000G030082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082F03LogDown = N3.frac (49338979479) (1148850607255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt23 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49338979479 : Int) * 1148850607255 = (49338979479 : Int) * 1148850607255 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082F03LogDown = q11EdgeS000G030082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082F03LogH0 : Rat := ((308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732 : Rat) / 308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125)
def q11EdgeS000G030082F03LogH1 : Rat := ((233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181 : Rat) / 701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375)
def q11EdgeS000G030082F03LogH2 : Rat := ((35454769272426993910275725845121314430015053958012677999169237770228648672 : Rat) / 177040274379976710949776959837021949221403720422428631247301965089804328125)
def q11EdgeS000G030082F03LogH3 : Rat := ((19189798621319891841470587518869007279523866956567 : Rat) / 134135878431193746293050731584979764670564069798125)
def q11EdgeS000G030082F03LogH4 : Rat := ((14540343909756267492988244 : Rat) / 130665914061228043604867475)
def q11EdgeS000G030082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F03LogP1 : Rat := ((2434334896029183111441 : Rat) / 1319857717790182258635025)
def q11EdgeS000G030082F03LogP2 : Rat := ((5925986386025413749110217944265377825096481 : Rat) / 1742024395210308393416243267337399541176156750625)
def q11EdgeS000G030082F03LogP3 : Rat := ((14425835452895530153398420986389009429116242713048736811599939121 : Rat) / 2299224342597100142204895582298986353524723641849722483731194351815640625)
def q11EdgeS000G030082F03LogP4 : Rat := ((35117314647358544058489388161062908628689931683127753670435614864963066460876958583361 : Rat) / 3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625)
def q11EdgeS000G030082F03LogP5 : Rat := ((85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201 : Rat) / 4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625)
def q11EdgeS000G030082F03LogP6 : Rat := ((208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641 : Rat) / 5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625)
theorem q11EdgeS000G030082F03LogH6_exact : hsum (q11EdgeS000G030082F03LogY ^ 2) 6 0 = q11EdgeS000G030082F03LogH6 := by
  have hBridge1 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt2 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge6 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge8 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082F03LogH5_exact : hsum (q11EdgeS000G030082F03LogY ^ 2) 5 1 = q11EdgeS000G030082F03LogH5 := by
  have hBridge1 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt2 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge6 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge8 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2434334896029183111441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319857717790182258635025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH6)) = q11EdgeS000G030082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 5 0 q11EdgeS000G030082F03LogH6 q11EdgeS000G030082F03LogH5 q11EdgeS000G030082F03LogH6_exact hBridge32
theorem q11EdgeS000G030082F03LogH4_exact : hsum (q11EdgeS000G030082F03LogY ^ 2) 4 2 = q11EdgeS000G030082F03LogH4 := by
  have hBridge1 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt2 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge6 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge8 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogH4 = N3.frac (14540343909756267492988244) (130665914061228043604867475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14518434895692004844985275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2434334896029183111441 : Int) * (1 : Int) * (14518434895692004844985275 : Int) = (2434334896029183111441 : Int) * 1319857717790182258635025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH5) = N3.frac (2434334896029183111441) (14518434895692004844985275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14518434895692004844985275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130665914061228043604867475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14518434895692004844985275 + (2434334896029183111441 : Int) * 9) * (130665914061228043604867475 : Int) = (14540343909756267492988244 : Int) * 9 * 14518434895692004844985275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH5)) = N3.frac (14540343909756267492988244) (130665914061228043604867475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130665914061228043604867475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130665914061228043604867475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14540343909756267492988244 : Int) * 130665914061228043604867475 = (14540343909756267492988244 : Int) * 130665914061228043604867475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH5)) = q11EdgeS000G030082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 4 1 q11EdgeS000G030082F03LogH5 q11EdgeS000G030082F03LogH4 q11EdgeS000G030082F03LogH5_exact hBridge32
theorem q11EdgeS000G030082F03LogH3_exact : hsum (q11EdgeS000G030082F03LogY ^ 2) 3 3 = q11EdgeS000G030082F03LogH3 := by
  have hBridge1 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt2 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge6 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge8 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogH3 = N3.frac (19189798621319891841470587518869007279523866956567) (134135878431193746293050731584979764670564069798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F03LogH4 = N3.frac (14540343909756267492988244) (130665914061228043604867475) := rfl
  have hInt19 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130665914061228043604867475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19162268347313392327578675940711394952937724256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2434334896029183111441 : Int) * (14540343909756267492988244 : Int) * (19162268347313392327578675940711394952937724256875 : Int) = (3932896286642787698844511165373189512306099956 : Int) * 1319857717790182258635025 * 130665914061228043604867475 := rfl
  have hBridge23 : ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH4) = N3.frac (3932896286642787698844511165373189512306099956) (19162268347313392327578675940711394952937724256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19162268347313392327578675940711394952937724256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134135878431193746293050731584979764670564069798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19162268347313392327578675940711394952937724256875 + (3932896286642787698844511165373189512306099956 : Int) * 7) * (134135878431193746293050731584979764670564069798125 : Int) = (19189798621319891841470587518869007279523866956567 : Int) * 7 * 19162268347313392327578675940711394952937724256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH4)) = N3.frac (19189798621319891841470587518869007279523866956567) (134135878431193746293050731584979764670564069798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134135878431193746293050731584979764670564069798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134135878431193746293050731584979764670564069798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19189798621319891841470587518869007279523866956567 : Int) * 134135878431193746293050731584979764670564069798125 = (19189798621319891841470587518869007279523866956567 : Int) * 134135878431193746293050731584979764670564069798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH4)) = q11EdgeS000G030082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 3 2 q11EdgeS000G030082F03LogH4 q11EdgeS000G030082F03LogH3 q11EdgeS000G030082F03LogH4_exact hBridge32
theorem q11EdgeS000G030082F03LogH2_exact : hsum (q11EdgeS000G030082F03LogY ^ 2) 2 4 = q11EdgeS000G030082F03LogH2 := by
  have hBridge1 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt2 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge6 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge8 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogH2 = N3.frac (35454769272426993910275725845121314430015053958012677999169237770228648672) (177040274379976710949776959837021949221403720422428631247301965089804328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F03LogH3 = N3.frac (19189798621319891841470587518869007279523866956567) (134135878431193746293050731584979764670564069798125) := rfl
  have hInt19 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134135878431193746293050731584979764670564069798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2434334896029183111441 : Int) * (19189798621319891841470587518869007279523866956567 : Int) * (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) = (46714396431651720320333877716924585734309873526951749708844752267783047 : Int) * 1319857717790182258635025 * 134135878431193746293050731584979764670564069798125 := rfl
  have hBridge23 : ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH3) = N3.frac (46714396431651720320333877716924585734309873526951749708844752267783047) (177040274379976710949776959837021949221403720422428631247301965089804328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177040274379976710949776959837021949221403720422428631247301965089804328125 + (46714396431651720320333877716924585734309873526951749708844752267783047 : Int) * 5) * (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) = (35454769272426993910275725845121314430015053958012677999169237770228648672 : Int) * 5 * 177040274379976710949776959837021949221403720422428631247301965089804328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH3)) = N3.frac (35454769272426993910275725845121314430015053958012677999169237770228648672) (177040274379976710949776959837021949221403720422428631247301965089804328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35454769272426993910275725845121314430015053958012677999169237770228648672 : Int) * 177040274379976710949776959837021949221403720422428631247301965089804328125 = (35454769272426993910275725845121314430015053958012677999169237770228648672 : Int) * 177040274379976710949776959837021949221403720422428631247301965089804328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH3)) = q11EdgeS000G030082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 2 3 q11EdgeS000G030082F03LogH3 q11EdgeS000G030082F03LogH2 q11EdgeS000G030082F03LogH3_exact hBridge32
theorem q11EdgeS000G030082F03LogH1_exact : hsum (q11EdgeS000G030082F03LogY ^ 2) 1 5 = q11EdgeS000G030082F03LogH1 := by
  have hBridge1 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt2 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge6 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge8 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogH1 = N3.frac (233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181) (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F03LogH2 = N3.frac (35454769272426993910275725845121314430015053958012677999169237770228648672) (177040274379976710949776959837021949221403720422428631247301965089804328125) := rfl
  have hInt19 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177040274379976710949776959837021949221403720422428631247301965089804328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233667972500103736106276067553545275569527271723887925870816101297138005236098077782138399717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2434334896029183111441 : Int) * (35454769272426993910275725845121314430015053958012677999169237770228648672 : Int) * (233667972500103736106276067553545275569527271723887925870816101297138005236098077782138399717578125 : Int) = (86308782070532242370955871858328111932749334880488711578753446630729434132441267118245812656352 : Int) * 1319857717790182258635025 * 177040274379976710949776959837021949221403720422428631247301965089804328125 := rfl
  have hBridge23 : ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH2) = N3.frac (86308782070532242370955871858328111932749334880488711578753446630729434132441267118245812656352) (233667972500103736106276067553545275569527271723887925870816101297138005236098077782138399717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233667972500103736106276067553545275569527271723887925870816101297138005236098077782138399717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233667972500103736106276067553545275569527271723887925870816101297138005236098077782138399717578125 + (86308782070532242370955871858328111932749334880488711578753446630729434132441267118245812656352 : Int) * 3) * (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 : Int) = (233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181 : Int) * 3 * 233667972500103736106276067553545275569527271723887925870816101297138005236098077782138399717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH2)) = N3.frac (233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181) (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181 : Int) * 701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 = (233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181 : Int) * 701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH2)) = q11EdgeS000G030082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 1 4 q11EdgeS000G030082F03LogH2 q11EdgeS000G030082F03LogH1 q11EdgeS000G030082F03LogH2_exact hBridge32
theorem q11EdgeS000G030082F03LogH0_exact : hsum (q11EdgeS000G030082F03LogY ^ 2) 0 6 = q11EdgeS000G030082F03LogH0 := by
  have hBridge1 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt2 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge6 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge8 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082F03LogH0 = N3.frac (308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732) (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082F03LogH1 = N3.frac (233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181) (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375) := rfl
  have hInt19 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2434334896029183111441 : Int) * (233926898846315332833388935169120259905325519728529392005552361637030193538495401583493137155547181 : Int) * (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) = (189818804327158090164750931170924968629620109880414514824132819000725431665602420246848903594046603590132402378152132607 : Int) * 1319857717790182258635025 * 701003917500311208318828202660635826708581815171663777612448303891414015708294233346415199152734375 := rfl
  have hBridge23 : ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH1) = N3.frac (189818804327158090164750931170924968629620109880414514824132819000725431665602420246848903594046603590132402378152132607) (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 + (189818804327158090164750931170924968629620109880414514824132819000725431665602420246848903594046603590132402378152132607 : Int) * 1) * (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) = (308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732 : Int) * 1 * 308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH1)) = N3.frac (308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732) (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732 : Int) * 308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 = (308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732 : Int) * 308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082F03LogY ^ 2) * q11EdgeS000G030082F03LogH1)) = q11EdgeS000G030082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 0 5 q11EdgeS000G030082F03LogH1 q11EdgeS000G030082F03LogH0 q11EdgeS000G030082F03LogH1_exact hBridge32
theorem q11EdgeS000G030082F03LogP0_exact : (q11EdgeS000G030082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F03LogP0 := by
  have hBridge1 : q11EdgeS000G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082F03LogP1_exact : (q11EdgeS000G030082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F03LogP1 := by
  have hBridge1 : q11EdgeS000G030082F03LogP1 = N3.frac (2434334896029183111441) (1319857717790182258635025) := rfl
  have hBridge2 : q11EdgeS000G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt4 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge8 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge10 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2434334896029183111441 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1 * 1319857717790182258635025 := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogP0 * (q11EdgeS000G030082F03LogY ^ 2)) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2434334896029183111441 : Int) * 1319857717790182258635025 = (2434334896029183111441 : Int) * 1319857717790182258635025 := rfl
  have hBridge19 : (q11EdgeS000G030082F03LogP0 * (q11EdgeS000G030082F03LogY ^ 2)) = q11EdgeS000G030082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 0 q11EdgeS000G030082F03LogP0 q11EdgeS000G030082F03LogP1 q11EdgeS000G030082F03LogP0_exact hBridge19
theorem q11EdgeS000G030082F03LogP2_exact : (q11EdgeS000G030082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F03LogP2 := by
  have hBridge1 : q11EdgeS000G030082F03LogP2 = N3.frac (5925986386025413749110217944265377825096481) (1742024395210308393416243267337399541176156750625) := rfl
  have hBridge2 : q11EdgeS000G030082F03LogP1 = N3.frac (2434334896029183111441) (1319857717790182258635025) := rfl
  have hBridge3 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt4 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge8 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge10 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge9.trans hBridge8
  have hInt11 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1742024395210308393416243267337399541176156750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2434334896029183111441 : Int) * (2434334896029183111441 : Int) * (1742024395210308393416243267337399541176156750625 : Int) = (5925986386025413749110217944265377825096481 : Int) * 1319857717790182258635025 * 1319857717790182258635025 := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogP1 * (q11EdgeS000G030082F03LogY ^ 2)) = N3.frac (5925986386025413749110217944265377825096481) (1742024395210308393416243267337399541176156750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742024395210308393416243267337399541176156750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1742024395210308393416243267337399541176156750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5925986386025413749110217944265377825096481 : Int) * 1742024395210308393416243267337399541176156750625 = (5925986386025413749110217944265377825096481 : Int) * 1742024395210308393416243267337399541176156750625 := rfl
  have hBridge19 : (q11EdgeS000G030082F03LogP1 * (q11EdgeS000G030082F03LogY ^ 2)) = q11EdgeS000G030082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 1 q11EdgeS000G030082F03LogP1 q11EdgeS000G030082F03LogP2 q11EdgeS000G030082F03LogP1_exact hBridge19
theorem q11EdgeS000G030082F03LogP3_exact : (q11EdgeS000G030082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F03LogP3 := by
  have hBridge1 : q11EdgeS000G030082F03LogP3 = N3.frac (14425835452895530153398420986389009429116242713048736811599939121) (2299224342597100142204895582298986353524723641849722483731194351815640625) := rfl
  have hBridge2 : q11EdgeS000G030082F03LogP2 = N3.frac (5925986386025413749110217944265377825096481) (1742024395210308393416243267337399541176156750625) := rfl
  have hBridge3 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt4 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge8 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge10 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge9.trans hBridge8
  have hInt11 : (1742024395210308393416243267337399541176156750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2299224342597100142204895582298986353524723641849722483731194351815640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5925986386025413749110217944265377825096481 : Int) * (2434334896029183111441 : Int) * (2299224342597100142204895582298986353524723641849722483731194351815640625 : Int) = (14425835452895530153398420986389009429116242713048736811599939121 : Int) * 1742024395210308393416243267337399541176156750625 * 1319857717790182258635025 := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogP2 * (q11EdgeS000G030082F03LogY ^ 2)) = N3.frac (14425835452895530153398420986389009429116242713048736811599939121) (2299224342597100142204895582298986353524723641849722483731194351815640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2299224342597100142204895582298986353524723641849722483731194351815640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2299224342597100142204895582298986353524723641849722483731194351815640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14425835452895530153398420986389009429116242713048736811599939121 : Int) * 2299224342597100142204895582298986353524723641849722483731194351815640625 = (14425835452895530153398420986389009429116242713048736811599939121 : Int) * 2299224342597100142204895582298986353524723641849722483731194351815640625 := rfl
  have hBridge19 : (q11EdgeS000G030082F03LogP2 * (q11EdgeS000G030082F03LogY ^ 2)) = q11EdgeS000G030082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 2 q11EdgeS000G030082F03LogP2 q11EdgeS000G030082F03LogP3 q11EdgeS000G030082F03LogP2_exact hBridge19
theorem q11EdgeS000G030082F03LogP4_exact : (q11EdgeS000G030082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F03LogP4 := by
  have hBridge1 : q11EdgeS000G030082F03LogP4 = N3.frac (35117314647358544058489388161062908628689931683127753670435614864963066460876958583361) (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625) := rfl
  have hBridge2 : q11EdgeS000G030082F03LogP3 = N3.frac (14425835452895530153398420986389009429116242713048736811599939121) (2299224342597100142204895582298986353524723641849722483731194351815640625) := rfl
  have hBridge3 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt4 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge8 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge10 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge9.trans hBridge8
  have hInt11 : (2299224342597100142204895582298986353524723641849722483731194351815640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14425835452895530153398420986389009429116242713048736811599939121 : Int) * (2434334896029183111441 : Int) * (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 : Int) = (35117314647358544058489388161062908628689931683127753670435614864963066460876958583361 : Int) * 2299224342597100142204895582298986353524723641849722483731194351815640625 * 1319857717790182258635025 := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogP3 * (q11EdgeS000G030082F03LogY ^ 2)) = N3.frac (35117314647358544058489388161062908628689931683127753670435614864963066460876958583361) (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35117314647358544058489388161062908628689931683127753670435614864963066460876958583361 : Int) * 3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 = (35117314647358544058489388161062908628689931683127753670435614864963066460876958583361 : Int) * 3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 := rfl
  have hBridge19 : (q11EdgeS000G030082F03LogP3 * (q11EdgeS000G030082F03LogY ^ 2)) = q11EdgeS000G030082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 3 q11EdgeS000G030082F03LogP3 q11EdgeS000G030082F03LogP4 q11EdgeS000G030082F03LogP3_exact hBridge19
theorem q11EdgeS000G030082F03LogP5_exact : (q11EdgeS000G030082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F03LogP5 := by
  have hBridge1 : q11EdgeS000G030082F03LogP5 = N3.frac (85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201) (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625) := rfl
  have hBridge2 : q11EdgeS000G030082F03LogP4 = N3.frac (35117314647358544058489388161062908628689931683127753670435614864963066460876958583361) (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625) := rfl
  have hBridge3 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt4 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge8 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge10 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge9.trans hBridge8
  have hInt11 : (3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35117314647358544058489388161062908628689931683127753670435614864963066460876958583361 : Int) * (2434334896029183111441 : Int) * (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 : Int) = (85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201 : Int) * 3034648993507840728652935942253834747656198334076466569750858458404389678390884127040758437890625 * 1319857717790182258635025 := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogP4 * (q11EdgeS000G030082F03LogY ^ 2)) = N3.frac (85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201) (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201 : Int) * 4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 = (85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201 : Int) * 4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 := rfl
  have hBridge19 : (q11EdgeS000G030082F03LogP4 * (q11EdgeS000G030082F03LogY ^ 2)) = q11EdgeS000G030082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 4 q11EdgeS000G030082F03LogP4 q11EdgeS000G030082F03LogP5 q11EdgeS000G030082F03LogP4_exact hBridge19
theorem q11EdgeS000G030082F03LogP6_exact : (q11EdgeS000G030082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F03LogP6 := by
  have hBridge1 : q11EdgeS000G030082F03LogP6 = N3.frac (208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641) (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625) := rfl
  have hBridge2 : q11EdgeS000G030082F03LogP5 = N3.frac (85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201) (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625) := rfl
  have hBridge3 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hInt4 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge8 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge10 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge9.trans hBridge8
  have hInt11 : (4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85487304500901670532196708653707111162899612379616563952176894721800239772499572376699269014383365551333201 : Int) * (2434334896029183111441 : Int) * (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 : Int) = (208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641 : Int) * 4005304894865532281574011422864048944429104430904944888124947349543913241255775163258603579424403161462149446552744140625 * 1319857717790182258635025 := rfl
  have hBridge15 : (q11EdgeS000G030082F03LogP5 * (q11EdgeS000G030082F03LogY ^ 2)) = N3.frac (208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641) (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641 : Int) * 5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 = (208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641 : Int) * 5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 := rfl
  have hBridge19 : (q11EdgeS000G030082F03LogP5 * (q11EdgeS000G030082F03LogY ^ 2)) = q11EdgeS000G030082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03LogY ^ 2) 5 q11EdgeS000G030082F03LogP5 q11EdgeS000G030082F03LogP6 q11EdgeS000G030082F03LogP5_exact hBridge19
def q11EdgeS000G030082F03LogPositive : QI := ⟨((976278786803 : Rat) / 274877906944), ((3905115147213 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082F03LogPositive_exact : logPos q11EdgeS000G030082F03LogArgument q11EdgeS000G030082F03LogK = q11EdgeS000G030082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082F03LogArgument q11EdgeS000G030082F03LogK q11EdgeS000G030082F03LogDown q11EdgeS000G030082F03LogUp q11EdgeS000G030082F03LogY q11EdgeS000G030082F03LogH0 q11EdgeS000G030082F03LogP6 q11EdgeS000G030082F03LogPositive
    q11EdgeS000G030082F03LogDown_exact q11EdgeS000G030082F03LogUp_exact q11EdgeS000G030082F03LogY_exact q11EdgeS000G030082F03LogH0_exact q11EdgeS000G030082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F03LogDown = N3.frac (599094793367) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G030082F03LogUp = N3.frac (1198189586735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082F03LogY = N3.frac (49338979479) (1148850607255) := rfl
  have hBridge7 : q11EdgeS000G030082F03LogH0 = N3.frac (308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732) (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125) := rfl
  have hBridge8 : q11EdgeS000G030082F03LogP6 = N3.frac (208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641) (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599094793367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599094793366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148850607255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148850607254 rfl
  have hInt15 : (0 : Int) * 1148850607255 ≤ (49338979479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49338979479 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G030082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49338979479 : Int) * (308598295708973143771363630491702693689670661289561170900445078733882045008360289991159324519273090036175639786939450960732 : Int) * (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 : Int) = (15225924979239399696697426832677057883723683551634018287972271691617545520674042731312299003875916529291789259087501503167082982818628 : Int) * 1148850607255 * 308408476904645985681198879560531768721041041179680756385620945914881319576694687570912475615679043432585507384561298828125 := rfl
  have hBridge21 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0) = N3.frac (15225924979239399696697426832677057883723683551634018287972271691617545520674042731312299003875916529291789259087501503167082982818628) (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15225924979239399696697426832677057883723683551634018287972271691617545520674042731312299003875916529291789259087501503167082982818628 : Int) * (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 : Int) = (30451849958478799393394853665354115767447367103268036575944543383235091041348085462624598007751833058583578518175003006334165965637256 : Int) * 1 * 354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) = N3.frac (30451849958478799393394853665354115767447367103268036575944543383235091041348085462624598007751833058583578518175003006334165965637256) (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6073321276978112604256040945714803593948035144461922253058000709918020987033555647610646846297993712597303835481396198862564793507644404354531950501708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49338979479 : Int) * (208104728514017585575261853748188562794372210663415275221169943368862417332574431271098063367199012682924678506463293210906252641 : Int) * (6073321276978112604256040945714803593948035144461922253058000709918020987033555647610646846297993712597303835481396198862564793507644404354531950501708984375 : Int) = (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039 : Int) * 1148850607255 * 5286432577591067327494843528601294018513501268264533745117779795813771232225186945819513481019571568139766918890399850348438586557488379150390625 := rfl
  have hBridge31 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) = N3.frac (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039) (6073321276978112604256040945714803593948035144461922253058000709918020987033555647610646846297993712597303835481396198862564793507644404354531950501708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148850607255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49338979479 : Int) * (49338979479 : Int) * (1319857717790182258635025 : Int) = (2434334896029183111441 : Int) * 1148850607255 * 1148850607255 := rfl
  have hBridge36 : (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) = N3.frac (2434334896029183111441) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G030082F03LogY ^ 2) = (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogY) := pow_two q11EdgeS000G030082F03LogY
  have hBridge38 : (q11EdgeS000G030082F03LogY ^ 2) = N3.frac (2434334896029183111441) (1319857717790182258635025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319857717790182258635025 - (2434334896029183111441 : Int) * 1) * (1319857717790182258635025 : Int) = (1317423382894153075523584 : Int) * 1 * 1319857717790182258635025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2)) = N3.frac (1317423382894153075523584) (1319857717790182258635025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6073321276978112604256040945714803593948035144461922253058000709918020987033555647610646846297993712597303835481396198862564793507644404354531950501708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319857717790182258635025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6062119692352689645947275847512489443871182369513544443246086410942587056617672800305475439931825010738483253914399514846737859159137148512029900800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317423382894153075523584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039 : Int) * 1319857717790182258635025 * (6062119692352689645947275847512489443871182369513544443246086410942587056617672800305475439931825010738483253914399514846737859159137148512029900800000000000 : Int) = (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039 : Int) * 6073321276978112604256040945714803593948035144461922253058000709918020987033555647610646846297993712597303835481396198862564793507644404354531950501708984375 * (1317423382894153075523584 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))) = N3.frac (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039) (6062119692352689645947275847512489443871182369513544443246086410942587056617672800305475439931825010738483253914399514846737859159137148512029900800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6062119692352689645947275847512489443871182369513544443246086410942587056617672800305475439931825010738483253914399514846737859159137148512029900800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039 : Int) * (3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 : Int) = (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039 : Int) * 1 * 6062119692352689645947275847512489443871182369513544443246086410942587056617672800305475439931825010738483253914399514846737859159137148512029900800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2)))) = N3.frac (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039) (3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G030082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G030082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G030082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G030082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198189586735 : Int) * 549755813888 - (599094793367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G030082F03LogUp - q11EdgeS000G030082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198189586734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599094793367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198189586734 : Int) = (1 : Int) * 1099511627776 * (599094793367 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G030082F03LogUp - q11EdgeS000G030082F03LogDown) / q11EdgeS000G030082F03LogDown) = N3.frac (1) (1198189586734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33341658307939793052710017161318691941291503032324494437853475260184228811397200401680114919625037559061657896529197331657058225375254316816164454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30451849958478799393394853665354115767447367103268036575944543383235091041348085462624598007751833058583578518175003006334165965637256 : Int) * 3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 - (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039 : Int) * 354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875) * (33341658307939793052710017161318691941291503032324494437853475260184228811397200401680114919625037559061657896529197331657058225375254316816164454400000000000 : Int) = (2865569941977450941905742830131237868713939617609502045840252608101495779236049076322444069714728388803706925205143170033623448829659376726782825761627123107 : Int) * 354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 * 3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) = N3.frac (2865569941977450941905742830131237868713939617609502045840252608101495779236049076322444069714728388803706925205143170033623448829659376726782825761627123107) (33341658307939793052710017161318691941291503032324494437853475260184228811397200401680114919625037559061657896529197331657058225375254316816164454400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G030082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33341658307939793052710017161318691941291503032324494437853475260184228811397200401680114919625037559061657896529197331657058225375254316816164454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2865569941977450941905742830131237868713939617609502045840252608101495779236049076322444069714728388803706925205143170033623448829659376726782825761627123107 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 33341658307939793052710017161318691941291503032324494437853475260184228811397200401680114919625037559061657896529197331657058225375254316816164454400000000000) * (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 : Int) = (231287016013056977835604730545435171131911071983898902712107470138366438660298278474660734839485310102968483825917968702747872031542539884463273774420079769019189327 : Int) * 33341658307939793052710017161318691941291503032324494437853475260184228811397200401680114919625037559061657896529197331657058225375254316816164454400000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) + ((q11EdgeS000G030082F03LogK : Rat) * L2.lo)) = N3.frac (231287016013056977835604730545435171131911071983898902712107470138366438660298278474660734839485310102968483825917968702747872031542539884463273774420079769019189327) (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30451849958478799393394853665354115767447367103268036575944543383235091041348085462624598007751833058583578518175003006334165965637256 : Int) * 3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 + (10267674929635979818542971012133374733134033398610111240192441022247894936346223782724803234270873728471881446533064792599663618047088554039 : Int) * 354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875) * (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 : Int) = (573113988395490233558918256424558775331860376908749234957797475504788612693950313155226533866330321749875615832873039283003054511416962783876484559515062393 : Int) * 354315265974492183380643367619542530025887214855053698540658342664558915536941411361575298485528249046703379813465534970462926123046875 * 3031059846176344822973637923756244721935591184756772221623043205471293528308836400152737719965912505369241626957199757423368929579568574256014950400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) = N3.frac (573113988395490233558918256424558775331860376908749234957797475504788612693950313155226533866330321749875615832873039283003054511416962783876484559515062393) (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198189586734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((573113988395490233558918256424558775331860376908749234957797475504788612693950313155226533866330321749875615832873039283003054511416962783876484559515062393 : Int) * 1198189586734 + (1 : Int) * 6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000) * (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 : Int) = (573113988401055572913739689102327910813881828015281015058138434647393304837690078331899044555851871420410133442709781474222258362831939126473788879515062393 : Int) * 6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 * 1198189586734 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) + ((q11EdgeS000G030082F03LogUp - q11EdgeS000G030082F03LogDown) / q11EdgeS000G030082F03LogDown)) = N3.frac (573113988401055572913739689102327910813881828015281015058138434647393304837690078331899044555851871420410133442709781474222258362831939126473788879515062393) (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G030082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((573113988401055572913739689102327910813881828015281015058138434647393304837690078331899044555851871420410133442709781474222258362831939126473788879515062393 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000) * (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 : Int) = (231287016013111327294256417863638492715151344656308075542492034748321698850028100138016149482300772935598843819290099415897864477767435012517710121613096293320128433 : Int) * 6668331661587958610542003432263738388258300606464898887570695052036845762279440080336022983925007511812331579305839466331411645075050863363232890880000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) + ((q11EdgeS000G030082F03LogUp - q11EdgeS000G030082F03LogDown) / q11EdgeS000G030082F03LogDown)) + ((q11EdgeS000G030082F03LogK : Rat) * L2.hi)) = N3.frac (231287016013111327294256417863638492715151344656308075542492034748321698850028100138016149482300772935598843819290099415897864477767435012517710121613096293320128433) (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905115147212 : Int) * 65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 ≤ (231287016013056977835604730545435171131911071983898902712107470138366438660298278474660734839485310102968483825917968702747872031542539884463273774420079769019189327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4219870902915411200398743068030601489470912072730700831206840757167593998150709112061109479829646863749646606223127761439592689416845416893842854054951909695946752 rfl
  have hInt114 : (231287016013056977835604730545435171131911071983898902712107470138366438660298278474660734839485310102968483825917968702747872031542539884463273774420079769019189327 : Int) * 1099511627776 < ((3905115147212 : Int)+1) * 65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60900555479779497105675509200169968708364054787278077367725728110379727899109447922470364972563004618792653972935460776953099157019198170637728345945048090304053247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) + ((q11EdgeS000G030082F03LogK : Rat) * L2.lo))) = N3.frac (3905115147212) 1099511627776 := root129_rdn_cert (3905115147212 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905115147213 : Int)-1) * 65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 < (231287016013111327294256417863638492715151344656308075542492034748321698850028100138016149482300772935598843819290099415897864477767435012517710121613096293320128433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63977732653776540647108932786536288048170134322576487188157506500614408724250553057516272168064610893209658335215050752278181111442117457266929947846368833210155007 rfl
  have hInt118 : (231287016013111327294256417863638492715151344656308075542492034748321698850028100138016149482300772935598843819290099415897864477767435012517710121613096293320128433 : Int) * 1099511627776 ≤ (3905115147213 : Int) * 65120426382694908306074252268200570197834966860008778198932568867547321897260157034531474452392651482542300579158588538392691846436043587531571200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1142693728918367658965319481664282149664832537432291010775062366932913173009603977015202284328040589332642243943537786114510734993926130264641252153631166789844992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) + ((q11EdgeS000G030082F03LogUp - q11EdgeS000G030082F03LogDown) / q11EdgeS000G030082F03LogDown)) + ((q11EdgeS000G030082F03LogK : Rat) * L2.hi))) = N3.frac (3905115147213) 1099511627776 := root129_rup_cert (3905115147213 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G030082F03LogPositive.lo = N3.frac (976278786803) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G030082F03LogPositive.hi = N3.frac (3905115147213) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905115147212 : Int) * 274877906944 = (976278786803 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) + ((q11EdgeS000G030082F03LogK : Rat) * L2.lo))) = q11EdgeS000G030082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905115147213 : Int) * 1099511627776 = (3905115147213 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082F03LogY * q11EdgeS000G030082F03LogP6) / ((1 : Rat) - (q11EdgeS000G030082F03LogY ^ 2))))) + ((q11EdgeS000G030082F03LogUp - q11EdgeS000G030082F03LogDown) / q11EdgeS000G030082F03LogDown)) + ((q11EdgeS000G030082F03LogK : Rat) * L2.hi))) = q11EdgeS000G030082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G030082F03LogValue : QI := ⟨((976278786803 : Rat) / 274877906944), ((3905115147213 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082F03LogValue_exact : logI q11EdgeS000G030082F03LogArgument = q11EdgeS000G030082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082F03LogArgument q11EdgeS000G030082F03LogK q11EdgeS000G030082F03LogPositive q11EdgeS000G030082F03LogValue q11EdgeS000G030082F03LogK_exact q11EdgeS000G030082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F03LogArgument = N3.frac (2234246254039427235669699340361289245401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (2234246254039427235669699340361289245401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2234246254039427235669699340361289245400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F03LogPositive.lo = N3.frac (976278786803) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G030082F03LogPositive.hi = N3.frac (3905115147213) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082F03LogValue.lo = N3.frac (976278786803) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G030082F03LogValue.hi = N3.frac (3905115147213) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (976278786803 : Int) * 274877906944 = (976278786803 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G030082F03LogPositive.lo = q11EdgeS000G030082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905115147213 : Int) * 1099511627776 = (3905115147213 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082F03LogPositive.hi = q11EdgeS000G030082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082F03AtanMagnitude : Rat := ((47265870565307928549 : Rat) / 428641742000000000)
def q11EdgeS000G030082F03AtanReduced : Rat := ((428641742000000000 : Rat) / 47265870565307928549)
def q11EdgeS000G030082F03AtanRatio : Rat := ((428641742000000000 : Rat) / 47265870565307928549)
def q11EdgeS000G030082F03AtanDown : Rat := ((2492795403 : Rat) / 274877906944)
def q11EdgeS000G030082F03AtanUp : Rat := ((9971181613 : Rat) / 1099511627776)
def q11EdgeS000G030082F03AtanIndex : Nat := 0
theorem q11EdgeS000G030082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082F03AtanArgument = q11EdgeS000G030082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082F03AtanArgument = N3.frac (47265870565307928549) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (47265870565307928549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47265870565307928549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082F03AtanMagnitude = N3.frac (47265870565307928549) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47265870565307928549 : Int) * 428641742000000000 = (47265870565307928549 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082F03AtanArgument = q11EdgeS000G030082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082F03AtanMagnitude = q11EdgeS000G030082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G030082F03AtanMagnitude = N3.frac (47265870565307928549) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (47265870565307928549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46837228823307928548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (47265870565307928549 : Int) = (428641742000000000 : Int) * 1 * (47265870565307928549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082F03AtanMagnitude) = N3.frac (428641742000000000) (47265870565307928549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082F03AtanReduced = N3.frac (428641742000000000) (47265870565307928549) := rfl
  have hInt14 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 47265870565307928549 = (428641742000000000 : Int) * 47265870565307928549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082F03AtanMagnitude) = q11EdgeS000G030082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082F03AtanIndex_exact : atIdx q11EdgeS000G030082F03AtanReduced = q11EdgeS000G030082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G030082F03AtanReduced = N3.frac (428641742000000000) (47265870565307928549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (47265870565307928549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47265870565307928548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 47265870565307928549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43836736629307928548 rfl
  have hBridge13 : q11EdgeS000G030082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082F03AtanIndex]
theorem q11EdgeS000G030082F03AtanRatio_exact : (q11EdgeS000G030082F03AtanReduced - (q11EdgeS000G030082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082F03AtanReduced * ((q11EdgeS000G030082F03AtanIndex : Rat) / 4)) = q11EdgeS000G030082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G030082F03AtanReduced = N3.frac (428641742000000000) (47265870565307928549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 47265870565307928549) * (47265870565307928549 : Int) = (428641742000000000 : Int) * 47265870565307928549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082F03AtanReduced - ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (47265870565307928549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 47265870565307928549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082F03AtanReduced * ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082F03AtanReduced * ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (47265870565307928549 : Int) = (428641742000000000 : Int) * 47265870565307928549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F03AtanReduced - ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F03AtanReduced * ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (47265870565307928549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082F03AtanRatio = N3.frac (428641742000000000) (47265870565307928549) := rfl
  have hInt35 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (47265870565307928549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 47265870565307928549 = (428641742000000000 : Int) * 47265870565307928549 := rfl
  have hBridge38 : ((q11EdgeS000G030082F03AtanReduced - ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082F03AtanReduced * ((q11EdgeS000G030082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082F03AtanDown_exact : rdn q11EdgeS000G030082F03AtanRatio = q11EdgeS000G030082F03AtanDown := by
  have hBridge1 : q11EdgeS000G030082F03AtanRatio = N3.frac (428641742000000000) (47265870565307928549) := rfl
  have hInt2 : 0 < (47265870565307928549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9971181612 : Int) * 47265870565307928549 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23189763526401359012 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((9971181612 : Int)+1) * 47265870565307928549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24076107038906569536 rfl
  have hBridge5 : (rdn q11EdgeS000G030082F03AtanRatio) = N3.frac (9971181612) 1099511627776 := root129_rdn_cert (9971181612 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9971181612 : Int) * 274877906944 = (2492795403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082F03AtanRatio) = q11EdgeS000G030082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082F03AtanUp_exact : rup q11EdgeS000G030082F03AtanRatio = q11EdgeS000G030082F03AtanUp := by
  have hBridge1 : q11EdgeS000G030082F03AtanRatio = N3.frac (428641742000000000) (47265870565307928549) := rfl
  have hInt2 : 0 < (47265870565307928549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9971181613 : Int)-1) * 47265870565307928549 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23189763526401359011 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (9971181613 : Int) * 47265870565307928549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24076107038906569537 rfl
  have hBridge5 : (rup q11EdgeS000G030082F03AtanRatio) = N3.frac (9971181613) 1099511627776 := root129_rup_cert (9971181613 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082F03AtanUp = N3.frac (9971181613) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9971181613 : Int) * 1099511627776 = (9971181613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082F03AtanRatio) = q11EdgeS000G030082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082F03AtanH0 : Rat := ((135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051 : Rat) / (55 * 2 ^ 380))
def q11EdgeS000G030082F03AtanH1 : Rat := ((1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743 : Rat) / (165 * 2 ^ 304))
def q11EdgeS000G030082F03AtanH2 : Rat := ((4744671892553274170421094619711796717870762219826428774292690053313331 : Rat) / (55 * 2 ^ 228))
def q11EdgeS000G030082F03AtanH3 : Rat := ((62794881755607744228292448296905077425117681751 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G030082F03AtanH4 : Rat := ((831080574724766596218815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G030082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082F03AtanP1 : Rat := ((6214028921217932409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G030082F03AtanP2 : Rat := ((38614155433732900825745895912892543281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G030082F03AtanP3 : Rat := ((239949478633620820635583629539282853031538155916365093929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G030082F03AtanP4 : Rat := ((1491052999860484110294189289504923205843830098272856014163958568052458244961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G030082F03AtanP5 : Rat := ((9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G030082F03AtanP6 : Rat := ((57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G030082F03AtanH6_exact : hsum (-q11EdgeS000G030082F03AtanDown ^ 2) 6 0 = q11EdgeS000G030082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge8 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (-6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082F03AtanH5_exact : hsum (-q11EdgeS000G030082F03AtanDown ^ 2) 5 1 = q11EdgeS000G030082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge8 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (-6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6214028921217932409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH6)) = q11EdgeS000G030082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F03AtanDown ^ 2) 5 0 q11EdgeS000G030082F03AtanH6 q11EdgeS000G030082F03AtanH5 q11EdgeS000G030082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8ca793b32bbb337e : q11EdgeS000G030082F03AtanH4 = N3.frac (831080574724766596218815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanH4_exact : hsum (-q11EdgeS000G030082F03AtanDown ^ 2) 4 2 = q11EdgeS000G030082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge8 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (-6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F03AtanH4 = N3.frac (831080574724766596218815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8ca793b32bbb337e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6214028921217932409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-6214028921217932409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH5) = N3.frac (-6214028921217932409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-6214028921217932409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831080574724766596218815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH5)) = N3.frac (831080574724766596218815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831080574724766596218815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831080574724766596218815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH5)) = q11EdgeS000G030082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F03AtanDown ^ 2) 4 1 q11EdgeS000G030082F03AtanH5 q11EdgeS000G030082F03AtanH4 q11EdgeS000G030082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a38290986b417529 : q11EdgeS000G030082F03AtanH3 = N3.frac (62794881755607744228292448296905077425117681751) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanH3_exact : hsum (-q11EdgeS000G030082F03AtanDown ^ 2) 3 3 = q11EdgeS000G030082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge8 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (-6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F03AtanH3 = N3.frac (62794881755607744228292448296905077425117681751) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a38290986b417529
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F03AtanH4 = N3.frac (831080574724766596218815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8ca793b32bbb337e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6214028921217932409 : Int) * (831080574724766596218815 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-573817636355791181733479838958367960452815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH4) = N3.frac (-573817636355791181733479838958367960452815) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-573817636355791181733479838958367960452815 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62794881755607744228292448296905077425117681751 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH4)) = N3.frac (62794881755607744228292448296905077425117681751) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62794881755607744228292448296905077425117681751 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62794881755607744228292448296905077425117681751 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH4)) = q11EdgeS000G030082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F03AtanDown ^ 2) 3 2 q11EdgeS000G030082F03AtanH4 q11EdgeS000G030082F03AtanH3 q11EdgeS000G030082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdd715e549281a29 : q11EdgeS000G030082F03AtanH2 = N3.frac (4744671892553274170421094619711796717870762219826428774292690053313331) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanH2_exact : hsum (-q11EdgeS000G030082F03AtanDown ^ 2) 2 4 = q11EdgeS000G030082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge8 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (-6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F03AtanH2 = N3.frac (4744671892553274170421094619711796717870762219826428774292690053313331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdd715e549281a29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F03AtanH3 = N3.frac (62794881755607744228292448296905077425117681751) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a38290986b417529
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6214028921217932409 : Int) * (62794881755607744228292448296905077425117681751 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-55744173047686688060007120731656137875039708142396476309070109737 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH3) = N3.frac (-55744173047686688060007120731656137875039708142396476309070109737) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-55744173047686688060007120731656137875039708142396476309070109737 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4744671892553274170421094619711796717870762219826428774292690053313331 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH3)) = N3.frac (4744671892553274170421094619711796717870762219826428774292690053313331) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4744671892553274170421094619711796717870762219826428774292690053313331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4744671892553274170421094619711796717870762219826428774292690053313331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH3)) = q11EdgeS000G030082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F03AtanDown ^ 2) 2 3 q11EdgeS000G030082F03AtanH3 q11EdgeS000G030082F03AtanH2 q11EdgeS000G030082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e153ffdc2ca9aff0 : q11EdgeS000G030082F03AtanH1 = N3.frac (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanH1_exact : hsum (-q11EdgeS000G030082F03AtanDown ^ 2) 1 5 = q11EdgeS000G030082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge8 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (-6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F03AtanH1 = N3.frac (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e153ffdc2ca9aff0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F03AtanH2 = N3.frac (4744671892553274170421094619711796717870762219826428774292690053313331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdd715e549281a29
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6214028921217932409 : Int) * (4744671892553274170421094619711796717870762219826428774292690053313331 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-29483528362015868003697688916163947184612524718759456564834318494826593923254763656644379 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH2) = N3.frac (-29483528362015868003697688916163947184612524718759456564834318494826593923254763656644379) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-29483528362015868003697688916163947184612524718759456564834318494826593923254763656644379 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH2)) = N3.frac (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH2)) = q11EdgeS000G030082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F03AtanDown ^ 2) 1 4 q11EdgeS000G030082F03AtanH2 q11EdgeS000G030082F03AtanH1 q11EdgeS000G030082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d9d79676b017dac : q11EdgeS000G030082F03AtanH0 = N3.frac (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanH0_exact : hsum (-q11EdgeS000G030082F03AtanDown ^ 2) 0 6 = q11EdgeS000G030082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge8 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (-6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082F03AtanH0 = N3.frac (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d9d79676b017dac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082F03AtanH1 = N3.frac (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e153ffdc2ca9aff0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-6214028921217932409 : Int) * (1792503208589261708312221112733504289883738348851867622190109092476371064009966537150419757743 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-3712888926516537469292698462632244898084596997422829992481269718615408543793884538550838169785131552823042797629 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH1) = N3.frac (-3712888926516537469292698462632244898084596997422829992481269718615408543793884538550838169785131552823042797629) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-3712888926516537469292698462632244898084596997422829992481269718615408543793884538550838169785131552823042797629 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH1)) = N3.frac (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082F03AtanDown ^ 2)) * q11EdgeS000G030082F03AtanH1)) = q11EdgeS000G030082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082F03AtanDown ^ 2) 0 5 q11EdgeS000G030082F03AtanH1 q11EdgeS000G030082F03AtanH0 q11EdgeS000G030082F03AtanH1_exact hBridge33
theorem q11EdgeS000G030082F03AtanP0_exact : (q11EdgeS000G030082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fafd33e2068efaf1 : q11EdgeS000G030082F03AtanP1 = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanP1_exact : (q11EdgeS000G030082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G030082F03AtanP1 = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fafd33e2068efaf1
  have hBridge2 : q11EdgeS000G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge10 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6214028921217932409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03AtanP0 * (q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6214028921217932409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (6214028921217932409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F03AtanP0 * (q11EdgeS000G030082F03AtanDown ^ 2)) = q11EdgeS000G030082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03AtanDown ^ 2) 0 q11EdgeS000G030082F03AtanP0 q11EdgeS000G030082F03AtanP1 q11EdgeS000G030082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee6842ed92de0b43 : q11EdgeS000G030082F03AtanP2 = N3.frac (38614155433732900825745895912892543281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanP2_exact : (q11EdgeS000G030082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G030082F03AtanP2 = N3.frac (38614155433732900825745895912892543281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ee6842ed92de0b43
  have hBridge2 : q11EdgeS000G030082F03AtanP1 = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fafd33e2068efaf1
  have hBridge3 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge10 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6214028921217932409 : Int) * (6214028921217932409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (38614155433732900825745895912892543281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03AtanP1 * (q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (38614155433732900825745895912892543281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38614155433732900825745895912892543281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (38614155433732900825745895912892543281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F03AtanP1 * (q11EdgeS000G030082F03AtanDown ^ 2)) = q11EdgeS000G030082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03AtanDown ^ 2) 1 q11EdgeS000G030082F03AtanP1 q11EdgeS000G030082F03AtanP2 q11EdgeS000G030082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5d1ffba21623c763 : q11EdgeS000G030082F03AtanP3 = N3.frac (239949478633620820635583629539282853031538155916365093929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanP3_exact : (q11EdgeS000G030082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G030082F03AtanP3 = N3.frac (239949478633620820635583629539282853031538155916365093929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5d1ffba21623c763
  have hBridge2 : q11EdgeS000G030082F03AtanP2 = N3.frac (38614155433732900825745895912892543281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ee6842ed92de0b43
  have hBridge3 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge10 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38614155433732900825745895912892543281 : Int) * (6214028921217932409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (239949478633620820635583629539282853031538155916365093929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03AtanP2 * (q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (239949478633620820635583629539282853031538155916365093929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239949478633620820635583629539282853031538155916365093929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (239949478633620820635583629539282853031538155916365093929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F03AtanP2 * (q11EdgeS000G030082F03AtanDown ^ 2)) = q11EdgeS000G030082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03AtanDown ^ 2) 2 q11EdgeS000G030082F03AtanP2 q11EdgeS000G030082F03AtanP3 q11EdgeS000G030082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29e3077828cd4022 : q11EdgeS000G030082F03AtanP4 = N3.frac (1491052999860484110294189289504923205843830098272856014163958568052458244961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanP4_exact : (q11EdgeS000G030082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G030082F03AtanP4 = N3.frac (1491052999860484110294189289504923205843830098272856014163958568052458244961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_29e3077828cd4022
  have hBridge2 : q11EdgeS000G030082F03AtanP3 = N3.frac (239949478633620820635583629539282853031538155916365093929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5d1ffba21623c763
  have hBridge3 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge10 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239949478633620820635583629539282853031538155916365093929 : Int) * (6214028921217932409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1491052999860484110294189289504923205843830098272856014163958568052458244961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03AtanP3 * (q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (1491052999860484110294189289504923205843830098272856014163958568052458244961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1491052999860484110294189289504923205843830098272856014163958568052458244961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1491052999860484110294189289504923205843830098272856014163958568052458244961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F03AtanP3 * (q11EdgeS000G030082F03AtanDown ^ 2)) = q11EdgeS000G030082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03AtanDown ^ 2) 3 q11EdgeS000G030082F03AtanP3 q11EdgeS000G030082F03AtanP4 q11EdgeS000G030082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dea2af34286736e8 : q11EdgeS000G030082F03AtanP5 = N3.frac (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanP5_exact : (q11EdgeS000G030082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G030082F03AtanP5 = N3.frac (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dea2af34286736e8
  have hBridge2 : q11EdgeS000G030082F03AtanP4 = N3.frac (1491052999860484110294189289504923205843830098272856014163958568052458244961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_29e3077828cd4022
  have hBridge3 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge10 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1491052999860484110294189289504923205843830098272856014163958568052458244961 : Int) * (6214028921217932409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03AtanP4 * (q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F03AtanP4 * (q11EdgeS000G030082F03AtanDown ^ 2)) = q11EdgeS000G030082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03AtanDown ^ 2) 4 q11EdgeS000G030082F03AtanP4 q11EdgeS000G030082F03AtanP5 q11EdgeS000G030082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4acd10f512256ebe : q11EdgeS000G030082F03AtanP6 = N3.frac (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanP6_exact : (q11EdgeS000G030082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G030082F03AtanP6 = N3.frac (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4acd10f512256ebe
  have hBridge2 : q11EdgeS000G030082F03AtanP5 = N3.frac (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dea2af34286736e8
  have hBridge3 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2492795403 : Int) * (2492795403 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (6214028921217932409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082F03AtanDown ^ 2) = (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanDown) := pow_two q11EdgeS000G030082F03AtanDown
  have hBridge10 : (q11EdgeS000G030082F03AtanDown ^ 2) = N3.frac (6214028921217932409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9265446464201805998635318029294668943561402771687348192386934428200611791044419180777262841049 : Int) * (6214028921217932409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082F03AtanP5 * (q11EdgeS000G030082F03AtanDown ^ 2)) = N3.frac (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082F03AtanP5 * (q11EdgeS000G030082F03AtanDown ^ 2)) = q11EdgeS000G030082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082F03AtanDown ^ 2) 5 q11EdgeS000G030082F03AtanP5 q11EdgeS000G030082F03AtanP6 q11EdgeS000G030082F03AtanP5_exact hBridge19
def q11EdgeS000G030082F03AtanSeries : QI := ⟨((331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Rat) / (715 * 2 ^ 494)), ((331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G030082F03AtanShifted : QI := ⟨((331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Rat) / (715 * 2 ^ 494)), ((331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G030082F03AtanPositive : QI := ⟨((1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751 : Rat) / (13637542724609375 * 2 ^ 494)), ((1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS000G030082F03AtanValue : QI := ⟨((858568958951 : Rat) / 549755813888), ((107321119869 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_cef949507b0830a3 : q11EdgeS000G030082F03AtanSeries.lo = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d1e8251b05949e5 : q11EdgeS000G030082F03AtanSeries.hi = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanSeries_exact : atser q11EdgeS000G030082F03AtanRatio = q11EdgeS000G030082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082F03AtanRatio q11EdgeS000G030082F03AtanDown q11EdgeS000G030082F03AtanUp q11EdgeS000G030082F03AtanH0 q11EdgeS000G030082F03AtanP6 q11EdgeS000G030082F03AtanSeries
    q11EdgeS000G030082F03AtanDown_exact q11EdgeS000G030082F03AtanUp_exact q11EdgeS000G030082F03AtanH0_exact q11EdgeS000G030082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F03AtanDown = N3.frac (2492795403) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G030082F03AtanUp = N3.frac (9971181613) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082F03AtanH0 = N3.frac (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d9d79676b017dac
  have hBridge7 : q11EdgeS000G030082F03AtanP6 = N3.frac (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4acd10f512256ebe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2492795403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2492795403 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (2492795403 : Int) * (135440683411179505754739907645781040210063519145227550091079777307376053180977867592197989412997112383719960673882051 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (337625912986566630753227687240047529380204494863225726255995900178090743361825155378573826674561870202411490007193958897011553 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanH0) = N3.frac (337625912986566630753227687240047529380204494863225726255995900178090743361825155378573826674561870202411490007193958897011553) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2492795403 : Int) * (57575752296546454724355184609503043617016393336322563182742583345757879739506426447893153451569707361504992657041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (143524570649097695112820236333785537243006957884424718427117760696649602165668457338265671959246549644814904857020560382523 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanP6) = N3.frac (143524570649097695112820236333785537243006957884424718427117760696649602165668457338265671959246549644814904857020560382523) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (143524570649097695112820236333785537243006957884424718427117760696649602165668457338265671959246549644814904857020560382523 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (143524570649097695112820236333785537243006957884424718427117760696649602165668457338265671959246549644814904857020560382523 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanP6) / (13 : Rat)) = N3.frac (143524570649097695112820236333785537243006957884424718427117760696649602165668457338265671959246549644814904857020560382523) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((337625912986566630753227687240047529380204494863225726255995900178090743361825155378573826674561870202411490007193958897011553 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (143524570649097695112820236333785537243006957884424718427117760696649602165668457338265671959246549644814904857020560382523 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanH0) - ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanP6) / (13 : Rat))) = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((337625912986566630753227687240047529380204494863225726255995900178090743361825155378573826674561870202411490007193958897011553 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (143524570649097695112820236333785537243006957884424718427117760696649602165668457338265671959246549644814904857020560382523 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (331633805409093310776062325898678081035842640017968687409502417164083176885508239474534580391357200440465748521940008795512951882605674016739713655469 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanH0) + ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanP6) / (13 : Rat))) = N3.frac (331633805409093310776062325898678081035842640017968687409502417164083176885508239474534580391357200440465748521940008795512951882605674016739713655469) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9971181613 : Int) * 274877906944 - (2492795403 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G030082F03AtanUp - q11EdgeS000G030082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((331633805409093310776062325898678081035842640017968687409502417164083176885508239474534580391357200440465748521940008795512951882605674016739713655469 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanH0) + ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F03AtanUp - q11EdgeS000G030082F03AtanDown)) = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082F03AtanSeries.lo = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cef949507b0830a3
  have hBridge52 : q11EdgeS000G030082F03AtanSeries.hi = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d1e8251b05949e5
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanH0) - ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanP6) / (13 : Rat))) = q11EdgeS000G030082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanH0) + ((q11EdgeS000G030082F03AtanDown * q11EdgeS000G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G030082F03AtanUp - q11EdgeS000G030082F03AtanDown)) = q11EdgeS000G030082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c3286ef97a1ee81 : q11EdgeS000G030082F03AtanShifted.lo = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4acde45b05c9469 : q11EdgeS000G030082F03AtanShifted.hi = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanShifted_exact : atanS q11EdgeS000G030082F03AtanReduced = q11EdgeS000G030082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082F03AtanReduced q11EdgeS000G030082F03AtanRatio q11EdgeS000G030082F03AtanIndex q11EdgeS000G030082F03AtanSeries q11EdgeS000G030082F03AtanShifted
    q11EdgeS000G030082F03AtanIndex_exact q11EdgeS000G030082F03AtanRatio_exact q11EdgeS000G030082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F03AtanSeries.lo = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cef949507b0830a3
  have hBridge5 : q11EdgeS000G030082F03AtanSeries.hi = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d1e8251b05949e5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082F03AtanSeries.lo) = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082F03AtanSeries.hi) = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082F03AtanShifted.lo = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c3286ef97a1ee81
  have hBridge17 : q11EdgeS000G030082F03AtanShifted.hi = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4acde45b05c9469
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082F03AtanSeries.lo) = q11EdgeS000G030082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082F03AtanSeries.hi) = q11EdgeS000G030082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8a19531134861a9c : q11EdgeS000G030082F03AtanPositive.lo = N3.frac (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26777ec2de69b880 : q11EdgeS000G030082F03AtanPositive.hi = N3.frac (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082F03AtanPositive_exact : atanP q11EdgeS000G030082F03AtanMagnitude = q11EdgeS000G030082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082F03AtanMagnitude q11EdgeS000G030082F03AtanReduced q11EdgeS000G030082F03AtanShifted q11EdgeS000G030082F03AtanPositive
    q11EdgeS000G030082F03AtanReduced_exact q11EdgeS000G030082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F03AtanMagnitude = N3.frac (47265870565307928549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (47265870565307928549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46837228823307928548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082F03AtanShifted.lo = N3.frac (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c3286ef97a1ee81
  have hBridge24 : q11EdgeS000G030082F03AtanShifted.hi = N3.frac (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4acde45b05c9469
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (331633805442353450799829297210215138484797727509991316074554091602564168400014293298603669362763702921127569282000501784215692184844217387265120314029 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F03AtanShifted.hi) = N3.frac (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (331633805409093310776062310110975309635096177607742690693093320433317809598789212491580903759900962216935441312716093278392490952966139744478071577939 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F03AtanShifted.lo) = N3.frac (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082F03AtanPositive.lo = N3.frac (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a19531134861a9c
  have hBridge46 : q11EdgeS000G030082F03AtanPositive.hi = N3.frac (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26777ec2de69b880
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082F03AtanShifted.hi) = q11EdgeS000G030082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082F03AtanShifted.lo) = q11EdgeS000G030082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082F03AtanValue_exact : atanI q11EdgeS000G030082F03AtanArgument = q11EdgeS000G030082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082F03AtanArgument q11EdgeS000G030082F03AtanMagnitude q11EdgeS000G030082F03AtanPositive q11EdgeS000G030082F03AtanValue
    q11EdgeS000G030082F03AtanMagnitude_exact q11EdgeS000G030082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F03AtanArgument = N3.frac (47265870565307928549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (47265870565307928549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47265870565307928549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082F03AtanPositive.lo = N3.frac (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a19531134861a9c
  have hBridge10 : q11EdgeS000G030082F03AtanPositive.hi = N3.frac (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26777ec2de69b880
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1717137917902 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183804189966859179242909371262472110535741038899800693990612261340354148205028104394684163088975333786619409664393507389837066522080253519975627160815634576127819776 rfl
  have hInt13 : (1089329673567752044286542348219773112454696419229578312391635071518802608832755537711940537757950218256923801845186782833642119849049993306708642200250400973855735751 : Int) * 1099511627776 < ((1717137917902 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 513711501744370334956416259769438485904961358601903797529480621825939849687513276350946731814273653519404420258045784913364590543760722728148584039184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS000G030082F03AtanPositive.lo) = N3.frac (1717137917902) 1099511627776 := root129_rdn_cert (1717137917902 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1717137917904 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183804193801492578298616566226825711387915726017007018951217282730066529863005305545835727483841691306737318729344707626326162847674336065954291765495658191867871231 rfl
  have hInt17 : (1089329673568386431116044769419327334153838294842285026960246450388048770885411106971045604808624754168834331807398424355747785286806836940061256487168236531365888057 : Int) * 1099511627776 ≤ (1717137917904 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 513711497909736935900709064805084885052786671484697472568875600436227468029536075199795167419407295999286511193094584676875494218166640182169919434504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS000G030082F03AtanPositive.hi) = N3.frac (1717137917904) 1099511627776 := root129_rup_cert (1717137917904 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082F03AtanValue.lo = N3.frac (858568958951) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G030082F03AtanValue.hi = N3.frac (107321119869) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717137917902 : Int) * 549755813888 = (858568958951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082F03AtanPositive.lo) = q11EdgeS000G030082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717137917904 : Int) * 68719476736 = (107321119869 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082F03AtanPositive.hi) = q11EdgeS000G030082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082F03 : EV := ⟨⟨((5129191597213 : Rat) / 1099511627776), ((5129191597217 : Rat) / 1099511627776)⟩, ⟨((976278786803 : Rat) / 549755813888), ((3905115147213 : Rat) / 2199023255552)⟩, ⟨((858568958951 : Rat) / 549755813888), ((107321119869 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G030082F03AtU_exact : edge q11EdgeS000G030082F03U q11EdgeS000G030082Y = q11EdgeS000G030082F03 := by
  refine q11Edge082_exact q11EdgeS000G030082F03U q11EdgeS000G030082Y q11EdgeS000G030082F03LogArgument q11EdgeS000G030082F03AtanArgument q11EdgeS000G030082F03LogValue q11EdgeS000G030082F03AtanValue q11EdgeS000G030082F03
    q11EdgeS000G030082F03LogArgument_exact q11EdgeS000G030082F03AtanArgument_exact q11EdgeS000G030082F03LogValue_exact q11EdgeS000G030082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082F03U = N3.frac (47265870565307928549) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (47265870565307928549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47265870565307928549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082F03LogValue.lo = N3.frac (976278786803) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G030082F03LogValue.hi = N3.frac (3905115147213) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (976278786803 : Int) * (549755813888 : Int) = (976278786803 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.lo) = N3.frac (976278786803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905115147213 : Int) * (2199023255552 : Int) = (3905115147213 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.hi) = N3.frac (3905115147213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082F03AtanValue.lo = N3.frac (858568958951) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G030082F03AtanValue.hi = N3.frac (107321119869) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((976278786803 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426522972915 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.lo) - (1 : Rat)) = N3.frac (426522972915) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (880090837152500836873535488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47265870565307928549 : Int) * (426522972915 : Int) * (880090837152500836873535488000 : Int) = (4031995926186145869427976450067 : Int) * 8004379534691005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.lo) - (1 : Rat))) = N3.frac (4031995926186145869427976450067) (880090837152500836873535488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (858568958951 : Int) * (6875709665253912788074496 : Int) = (575028897174817394753125 : Int) * 1600875906938201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.lo) = N3.frac (575028897174817394753125) (6875709665253912788074496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (880090837152500836873535488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (880090837152500836873535488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4031995926186145869427976450067 : Int) * 6875709665253912788074496 + (575028897174817394753125 : Int) * 880090837152500836873535488000) * (880090837152500836873535488000 : Int) = (4105599625024522495956376450067 : Int) * 880090837152500836873535488000 * 6875709665253912788074496 := rfl
  have hBridge57 : ((q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.lo)) = N3.frac (4105599625024522495956376450067) (880090837152500836873535488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905115147213 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706091891661 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706091891661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (47265870565307928549 : Int) * (1706091891661 : Int) * (17601816743050016737470709760000 : Int) = (80639918523770183259124836929889 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.hi) - (1 : Rat))) = N3.frac (80639918523770183259124836929889) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (859463708156739098509312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (107321119869 : Int) * (859463708156739098509312 : Int) = (71878612146935893434375 : Int) * 1600875906938201 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.hi) = N3.frac (71878612146935893434375) (859463708156739098509312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (859463708156739098509312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((80639918523770183259124836929889 : Int) * 859463708156739098509312 + (71878612146935893434375 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (82111992500539430356660836929889 : Int) * 17601816743050016737470709760000 * 859463708156739098509312 := rfl
  have hBridge77 : ((q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.hi)) = N3.frac (82111992500539430356660836929889) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (880090837152500836873535488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5129191597213 : Int) * 880090837152500836873535488000 ≤ (4105599625024522495956376450067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485905105437193514842159316992 rfl
  have hInt80 : (4105599625024522495956376450067 : Int) * 1099511627776 < ((5129191597213 : Int)+1) * 880090837152500836873535488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394185731715307322031376171007 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.lo))) = N3.frac (5129191597213) 1099511627776 := root129_rdn_cert (5129191597213 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5129191597217 : Int)-1) * 17601816743050016737470709760000 < (82111992500539430356660836929889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10767212481021906821188748836863 rfl
  have hInt84 : (82111992500539430356660836929889 : Int) * 1099511627776 ≤ (5129191597217 : Int) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6834604262028109916281960923136 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.hi))) = N3.frac (5129191597217) 1099511627776 := root129_rup_cert (5129191597217 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082F03.g.lo = N3.frac (5129191597213) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5129191597213 : Int) * 1099511627776 = (5129191597213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.lo))) = q11EdgeS000G030082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082F03.g.hi = N3.frac (5129191597217) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5129191597217 : Int) * 1099511627776 = (5129191597217 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082F03AtanValue.hi))) = q11EdgeS000G030082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082F03.l.lo = N3.frac (976278786803) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (976278786803 : Int) * 549755813888 = (976278786803 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.lo) = q11EdgeS000G030082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082F03.l.hi = N3.frac (3905115147213) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905115147213 : Int) * 2199023255552 = (3905115147213 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082F03LogValue.hi) = q11EdgeS000G030082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082F03.a.lo = N3.frac (858568958951) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858568958951 : Int) * 549755813888 = (858568958951 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G030082F03AtanValue.lo = q11EdgeS000G030082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082F03.a.hi = N3.frac (107321119869) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107321119869 : Int) * 68719476736 = (107321119869 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G030082F03AtanValue.hi = q11EdgeS000G030082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082F03_exact : edge (q11EdgeS000G030082X + frequencyEdge 3) q11EdgeS000G030082Y = q11EdgeS000G030082F03 := by
  rw [q11EdgeS000G030082F03U_exact]
  exact q11EdgeS000G030082F03AtU_exact

end Li2Lean.P0.Q11Data
end
