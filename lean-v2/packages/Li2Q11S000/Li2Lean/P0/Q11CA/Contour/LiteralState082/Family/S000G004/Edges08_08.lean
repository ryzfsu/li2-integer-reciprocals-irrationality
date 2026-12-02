/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G004.Coordinates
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
def q11EdgeS000G004082P08U : Rat := ((57819165995712285391 : Rat) / 50000595632258045000)
def q11EdgeS000G004082P08LogArgument : Rat := ((3343212134195952523766592308568232022881 : Rat) / 2500059563580582286823785467222025000000)
def q11EdgeS000G004082P08AtanArgument : Rat := ((57819165995712285391 : Rat) / 395193315000000000)
theorem q11EdgeS000G004082P08U_exact : q11EdgeS000G004082X - pinnedEdge 8 = q11EdgeS000G004082P08U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (40 : Int) * 50000595632258045000) * (50000595632258045000 : Int) = (57819165995712285391 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 8) = N3.frac (57819165995712285391) (50000595632258045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P08U = N3.frac (57819165995712285391) (50000595632258045000) := rfl
  have hInt9 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57819165995712285391 : Int) * 50000595632258045000 = (57819165995712285391 : Int) * 50000595632258045000 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 8) = q11EdgeS000G004082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P08LogArgument_exact : q11EdgeS000G004082P08U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P08LogArgument := by
  have hBridge1 : q11EdgeS000G004082P08U = N3.frac (57819165995712285391) (50000595632258045000) := rfl
  have hInt2 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57819165995712285391 : Int) * (57819165995712285391 : Int) * (2500059563580582286823785467222025000000 : Int) = (3343055956439731834541592308568232022881 : Int) * 50000595632258045000 * 50000595632258045000 := rfl
  have hBridge6 : (q11EdgeS000G004082P08U * q11EdgeS000G004082P08U) = N3.frac (3343055956439731834541592308568232022881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08U ^ 2) = (q11EdgeS000G004082P08U * q11EdgeS000G004082P08U) := pow_two q11EdgeS000G004082P08U
  have hBridge8 : (q11EdgeS000G004082P08U ^ 2) = N3.frac (3343055956439731834541592308568232022881) (2500059563580582286823785467222025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3343055956439731834541592308568232022881 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 2500059563580582286823785467222025000000) * (2500059563580582286823785467222025000000 : Int) = (3343212134195952523766592308568232022881 : Int) * 2500059563580582286823785467222025000000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P08U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (3343212134195952523766592308568232022881) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P08LogArgument = N3.frac (3343212134195952523766592308568232022881) (2500059563580582286823785467222025000000) := rfl
  have hInt23 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3343212134195952523766592308568232022881 : Int) * 2500059563580582286823785467222025000000 = (3343212134195952523766592308568232022881 : Int) * 2500059563580582286823785467222025000000 := rfl
  have hBridge26 : ((q11EdgeS000G004082P08U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P08AtanArgument_exact : q11EdgeS000G004082P08U / q11EdgeS000G004082Y = q11EdgeS000G004082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P08U = N3.frac (57819165995712285391) (50000595632258045000) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57819165995712285391 : Int) * 10000119126451609 * (395193315000000000 : Int) = (57819165995712285391 : Int) * 50000595632258045000 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P08U / q11EdgeS000G004082Y) = N3.frac (57819165995712285391) (395193315000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P08AtanArgument = N3.frac (57819165995712285391) (395193315000000000) := rfl
  have hInt10 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57819165995712285391 : Int) * 395193315000000000 = (57819165995712285391 : Int) * 395193315000000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P08U / q11EdgeS000G004082Y) = q11EdgeS000G004082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P08LogK : Int := 1
def q11EdgeS000G004082P08LogDown : Rat := ((735162607567 : Rat) / 1099511627776)
def q11EdgeS000G004082P08LogUp : Rat := ((45947662973 : Rat) / 68719476736)
def q11EdgeS000G004082P08LogY : Rat := ((-364349020209 : Rat) / 1834674235343)
theorem q11EdgeS000G004082P08LogK_exact : logRed q11EdgeS000G004082P08LogArgument = q11EdgeS000G004082P08LogK := by
  have hBridge1 : q11EdgeS000G004082P08LogArgument = N3.frac (3343212134195952523766592308568232022881) (2500059563580582286823785467222025000000) := rfl
  have hInt2 : (2500059563580582286823785467222025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1089899074321941430763664916802688159521 : Int) * 3343212134195952523766592308568232022881 + (-1457470799257061204033044736888214596506 : Int) * 2500059563580582286823785467222025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P08LogArgument.num = (3343212134195952523766592308568232022881 : Int) ∧ q11EdgeS000G004082P08LogArgument.den = (2500059563580582286823785467222025000000 : Nat) := N3.canonical hInt2 (1089899074321941430763664916802688159521) (-1457470799257061204033044736888214596506) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3343212134195952523766592308568232022881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3343212134195952523766592308568232022881 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3343212134195952523766592308568232022881 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2500059563580582286823785467222025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2500059563580582286823785467222025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2500059563580582286823785467222025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5000119127161164573647570934444050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3343212134195952523766592308568232022881 : Int) * 1 * (5000119127161164573647570934444050000000 : Int) = (3343212134195952523766592308568232022881 : Int) * 2500059563580582286823785467222025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P08LogArgument / pow2z (1 : Int)) = N3.frac (3343212134195952523766592308568232022881) (5000119127161164573647570934444050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5000119127161164573647570934444050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000119127161164573647570934444049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3343212134195952523766592308568232022881 : Int) * 3 ≤ (4 : Int) * 5000119127161164573647570934444050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9970840106056800723290506812071503931357 rfl
  have hBridge42 : (q11EdgeS000G004082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5000119127161164573647570934444050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000119127161164573647570934444049999999 rfl
  have hInt45 : (2 : Int) * 5000119127161164573647570934444050000000 ≤ (3343212134195952523766592308568232022881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29398148265528424004635056816596068643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3343212134195952523766592308568232022881 : Int) - (Nat.log2 2500059563580582286823785467222025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G004082P08LogDown_exact : rdn (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK) = q11EdgeS000G004082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogArgument = N3.frac (3343212134195952523766592308568232022881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5000119127161164573647570934444050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3343212134195952523766592308568232022881 : Int) * 1 * (5000119127161164573647570934444050000000 : Int) = (3343212134195952523766592308568232022881 : Int) * 2500059563580582286823785467222025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK) = N3.frac (3343212134195952523766592308568232022881) (5000119127161164573647570934444050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5000119127161164573647570934444050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735162607567 : Int) * 5000119127161164573647570934444050000000 ≤ (3343212134195952523766592308568232022881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 832910138249175240931849972211237142656 rfl
  have hInt18 : (3343212134195952523766592308568232022881 : Int) * 1099511627776 < ((735162607567 : Int)+1) * 5000119127161164573647570934444050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4167208988911989332715720962232812857343 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK)) = N3.frac (735162607567) 1099511627776 := root129_rdn_cert (735162607567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P08LogDown = N3.frac (735162607567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735162607567 : Int) * 1099511627776 = (735162607567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK)) = q11EdgeS000G004082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P08LogUp_exact : rup (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK) = q11EdgeS000G004082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogArgument = N3.frac (3343212134195952523766592308568232022881) (2500059563580582286823785467222025000000) := rfl
  have hInt10 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5000119127161164573647570934444050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3343212134195952523766592308568232022881 : Int) * 1 * (5000119127161164573647570934444050000000 : Int) = (3343212134195952523766592308568232022881 : Int) * 2500059563580582286823785467222025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK) = N3.frac (3343212134195952523766592308568232022881) (5000119127161164573647570934444050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5000119127161164573647570934444050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735162607568 : Int)-1) * 5000119127161164573647570934444050000000 < (3343212134195952523766592308568232022881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 832910138249175240931849972211237142655 rfl
  have hInt18 : (3343212134195952523766592308568232022881 : Int) * 1099511627776 ≤ (735162607568 : Int) * 5000119127161164573647570934444050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4167208988911989332715720962232812857344 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK)) = N3.frac (735162607568) 1099511627776 := root129_rup_cert (735162607568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P08LogUp = N3.frac (45947662973) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735162607568 : Int) * 68719476736 = (45947662973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P08LogArgument / pow2z q11EdgeS000G004082P08LogK)) = q11EdgeS000G004082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P08LogY_exact : logCoordinate q11EdgeS000G004082P08LogDown = q11EdgeS000G004082P08LogY := by
  have hBridge1 : q11EdgeS000G004082P08LogDown = N3.frac (735162607567) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735162607567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364349020209 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P08LogDown - (1 : Rat)) = N3.frac (-364349020209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735162607567 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834674235343 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P08LogDown + (1 : Rat)) = N3.frac (1834674235343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364349020209 : Int) * 1099511627776 * (1834674235343 : Int) = (-364349020209 : Int) * 1099511627776 * (1834674235343 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P08LogDown - (1 : Rat)) / (q11EdgeS000G004082P08LogDown + (1 : Rat))) = N3.frac (-364349020209) (1834674235343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P08LogDown = ((q11EdgeS000G004082P08LogDown - (1 : Rat)) / (q11EdgeS000G004082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P08LogDown = N3.frac (-364349020209) (1834674235343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt23 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364349020209 : Int) * 1834674235343 = (-364349020209 : Int) * 1834674235343 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P08LogDown = q11EdgeS000G004082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P08LogH0 : Rat := ((168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788 : Rat) / 166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865)
def q11EdgeS000G004082P08LogH1 : Rat := ((50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449 : Rat) / 148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155)
def q11EdgeS000G004082P08LogH2 : Rat := ((3021941800946008224865424091440377223911855767825901130071442468987091710048 : Rat) / 14682989975379484061313750512347964488630712171561197724282663729206548072865)
def q11EdgeS000G004082P08LogH3 : Rat := ((128578036625211515646468085106050065826415558437495 : Rat) / 872421929636050929539988896490524000272991747774477)
def q11EdgeS000G004082P08LogH4 : Rat := ((38221076924890963867237268 : Rat) / 333236925433310753282437251)
def q11EdgeS000G004082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P08LogP1 : Rat := ((132750208527258290403681 : Rat) / 3366029549831421750327649)
def q11EdgeS000G004082P08LogP2 : Rat := ((17622617864030559719627418230708407693938349761 : Rat) / 11330154930338323760259596058318493510038853867201)
def q11EdgeS000G004082P08LogP3 : Rat := ((2339406196246243888563082880112885460336172618068878674703495659870241 : Rat) / 38137636299686971587827923408696011658781070575483630452682243452484540449)
def q11EdgeS000G004082P08LogP4 : Rat := ((310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121 : Rat) / 128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401)
def q11EdgeS000G004082P08LogP5 : Rat := ((41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401 : Rat) / 432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249)
def q11EdgeS000G004082P08LogP6 : Rat := ((5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081 : Rat) / 1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601)
theorem q11EdgeS000G004082P08LogH6_exact : hsum (q11EdgeS000G004082P08LogY ^ 2) 6 0 = q11EdgeS000G004082P08LogH6 := by
  have hBridge1 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt2 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge6 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge8 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P08LogH5_exact : hsum (q11EdgeS000G004082P08LogY ^ 2) 5 1 = q11EdgeS000G004082P08LogH5 := by
  have hBridge1 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt2 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge6 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge8 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132750208527258290403681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3366029549831421750327649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH6)) = q11EdgeS000G004082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 5 0 q11EdgeS000G004082P08LogH6 q11EdgeS000G004082P08LogH5 q11EdgeS000G004082P08LogH6_exact hBridge32
theorem q11EdgeS000G004082P08LogH4_exact : hsum (q11EdgeS000G004082P08LogY ^ 2) 4 2 = q11EdgeS000G004082P08LogH4 := by
  have hBridge1 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt2 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge6 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge8 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogH4 = N3.frac (38221076924890963867237268) (333236925433310753282437251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37026325048145639253604139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132750208527258290403681 : Int) * (1 : Int) * (37026325048145639253604139 : Int) = (132750208527258290403681 : Int) * 3366029549831421750327649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH5) = N3.frac (132750208527258290403681) (37026325048145639253604139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37026325048145639253604139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333236925433310753282437251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37026325048145639253604139 + (132750208527258290403681 : Int) * 9) * (333236925433310753282437251 : Int) = (38221076924890963867237268 : Int) * 9 * 37026325048145639253604139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH5)) = N3.frac (38221076924890963867237268) (333236925433310753282437251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333236925433310753282437251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333236925433310753282437251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38221076924890963867237268 : Int) * 333236925433310753282437251 = (38221076924890963867237268 : Int) * 333236925433310753282437251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH5)) = q11EdgeS000G004082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 4 1 q11EdgeS000G004082P08LogH5 q11EdgeS000G004082P08LogH4 q11EdgeS000G004082P08LogH5_exact hBridge32
theorem q11EdgeS000G004082P08LogH3_exact : hsum (q11EdgeS000G004082P08LogY ^ 2) 3 3 = q11EdgeS000G004082P08LogH3 := by
  have hBridge1 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt2 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge6 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge8 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogH3 = N3.frac (128578036625211515646468085106050065826415558437495) (872421929636050929539988896490524000272991747774477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P08LogH4 = N3.frac (38221076924890963867237268) (333236925433310753282437251) := rfl
  have hInt19 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333236925433310753282437251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124631704233721561362855556641503428610427392539211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132750208527258290403681 : Int) * (38221076924890963867237268 : Int) * (124631704233721561362855556641503428610427392539211 : Int) = (563761770212850611944646923506662459426880842612 : Int) * 3366029549831421750327649 * 333236925433310753282437251 := rfl
  have hBridge23 : ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH4) = N3.frac (563761770212850611944646923506662459426880842612) (124631704233721561362855556641503428610427392539211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124631704233721561362855556641503428610427392539211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (872421929636050929539988896490524000272991747774477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124631704233721561362855556641503428610427392539211 + (563761770212850611944646923506662459426880842612 : Int) * 7) * (872421929636050929539988896490524000272991747774477 : Int) = (128578036625211515646468085106050065826415558437495 : Int) * 7 * 124631704233721561362855556641503428610427392539211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH4)) = N3.frac (128578036625211515646468085106050065826415558437495) (872421929636050929539988896490524000272991747774477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (872421929636050929539988896490524000272991747774477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (872421929636050929539988896490524000272991747774477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128578036625211515646468085106050065826415558437495 : Int) * 872421929636050929539988896490524000272991747774477 = (128578036625211515646468085106050065826415558437495 : Int) * 872421929636050929539988896490524000272991747774477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH4)) = q11EdgeS000G004082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 3 2 q11EdgeS000G004082P08LogH4 q11EdgeS000G004082P08LogH3 q11EdgeS000G004082P08LogH4_exact hBridge32
theorem q11EdgeS000G004082P08LogH2_exact : hsum (q11EdgeS000G004082P08LogY ^ 2) 2 4 = q11EdgeS000G004082P08LogH2 := by
  have hBridge1 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt2 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge6 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge8 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogH2 = N3.frac (3021941800946008224865424091440377223911855767825901130071442468987091710048) (14682989975379484061313750512347964488630712171561197724282663729206548072865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P08LogH3 = N3.frac (128578036625211515646468085106050065826415558437495) (872421929636050929539988896490524000272991747774477) := rfl
  have hInt19 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (872421929636050929539988896490524000272991747774477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2936597995075896812262750102469592897726142434312239544856532745841309614573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132750208527258290403681 : Int) * (128578036625211515646468085106050065826415558437495 : Int) * (2936597995075896812262750102469592897726142434312239544856532745841309614573 : Int) = (17068761174022282520534797794156865237142666702732317042981944629156419095 : Int) * 3366029549831421750327649 * 872421929636050929539988896490524000272991747774477 := rfl
  have hBridge23 : ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH3) = N3.frac (17068761174022282520534797794156865237142666702732317042981944629156419095) (2936597995075896812262750102469592897726142434312239544856532745841309614573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2936597995075896812262750102469592897726142434312239544856532745841309614573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14682989975379484061313750512347964488630712171561197724282663729206548072865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2936597995075896812262750102469592897726142434312239544856532745841309614573 + (17068761174022282520534797794156865237142666702732317042981944629156419095 : Int) * 5) * (14682989975379484061313750512347964488630712171561197724282663729206548072865 : Int) = (3021941800946008224865424091440377223911855767825901130071442468987091710048 : Int) * 5 * 2936597995075896812262750102469592897726142434312239544856532745841309614573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH3)) = N3.frac (3021941800946008224865424091440377223911855767825901130071442468987091710048) (14682989975379484061313750512347964488630712171561197724282663729206548072865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14682989975379484061313750512347964488630712171561197724282663729206548072865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14682989975379484061313750512347964488630712171561197724282663729206548072865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3021941800946008224865424091440377223911855767825901130071442468987091710048 : Int) * 14682989975379484061313750512347964488630712171561197724282663729206548072865 = (3021941800946008224865424091440377223911855767825901130071442468987091710048 : Int) * 14682989975379484061313750512347964488630712171561197724282663729206548072865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH3)) = q11EdgeS000G004082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 2 3 q11EdgeS000G004082P08LogH3 q11EdgeS000G004082P08LogH2 q11EdgeS000G004082P08LogH3_exact hBridge32
theorem q11EdgeS000G004082P08LogH1_exact : hsum (q11EdgeS000G004082P08LogY ^ 2) 1 5 = q11EdgeS000G004082P08LogH1 := by
  have hBridge1 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt2 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge6 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge8 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogH1 = N3.frac (50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449) (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P08LogH2 = N3.frac (3021941800946008224865424091440377223911855767825901130071442468987091710048) (14682989975379484061313750512347964488630712171561197724282663729206548072865) := rfl
  have hInt19 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14682989975379484061313750512347964488630712171561197724282663729206548072865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49423378137005883064129946519374836161978782004084449035928076397258739783114519886296342083276144385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132750208527258290403681 : Int) * (3021941800946008224865424091440377223911855767825901130071442468987091710048 : Int) * (49423378137005883064129946519374836161978782004084449035928076397258739783114519886296342083276144385 : Int) = (401163404232821056286808987263085628872317621536343183800902538380333901943829664420262466523886688 : Int) * 3366029549831421750327649 * 14682989975379484061313750512347964488630712171561197724282663729206548072865 := rfl
  have hBridge23 : ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH2) = N3.frac (401163404232821056286808987263085628872317621536343183800902538380333901943829664420262466523886688) (49423378137005883064129946519374836161978782004084449035928076397258739783114519886296342083276144385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49423378137005883064129946519374836161978782004084449035928076397258739783114519886296342083276144385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49423378137005883064129946519374836161978782004084449035928076397258739783114519886296342083276144385 + (401163404232821056286808987263085628872317621536343183800902538380333901943829664420262466523886688 : Int) * 3) * (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 : Int) = (50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449 : Int) * 3 * 49423378137005883064129946519374836161978782004084449035928076397258739783114519886296342083276144385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH2)) = N3.frac (50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449) (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449 : Int) * 148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 = (50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449 : Int) * 148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH2)) = q11EdgeS000G004082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 1 4 q11EdgeS000G004082P08LogH2 q11EdgeS000G004082P08LogH1 q11EdgeS000G004082P08LogH2_exact hBridge32
theorem q11EdgeS000G004082P08LogH0_exact : hsum (q11EdgeS000G004082P08LogY ^ 2) 0 6 = q11EdgeS000G004082P08LogH0 := by
  have hBridge1 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt2 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge6 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge8 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P08LogH0 = N3.frac (168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788) (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P08LogH1 = N3.frac (50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449) (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155) := rfl
  have hInt19 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132750208527258290403681 : Int) * (50626868349704346232990373481164093048595734868693478587330784012399741488946008879557129482847804449 : Int) * (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) = (2240242443501768251830276328091221178050717259728396094940860214695279078051105698114774158296766777297164894266538919258923 : Int) * 3366029549831421750327649 * 148270134411017649192389839558124508485936346012253347107784229191776219349343559658889026249828433155 := rfl
  have hBridge23 : ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH1) = N3.frac (2240242443501768251830276328091221178050717259728396094940860214695279078051105698114774158296766777297164894266538919258923) (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 + (2240242443501768251830276328091221178050717259728396094940860214695279078051105698114774158296766777297164894266538919258923 : Int) * 1) * (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) = (168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788 : Int) * 1 * 166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH1)) = N3.frac (168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788) (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788 : Int) * 166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 = (168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788 : Int) * 166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P08LogY ^ 2) * q11EdgeS000G004082P08LogH1)) = q11EdgeS000G004082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 0 5 q11EdgeS000G004082P08LogH1 q11EdgeS000G004082P08LogH0 q11EdgeS000G004082P08LogH1_exact hBridge32
theorem q11EdgeS000G004082P08LogP0_exact : (q11EdgeS000G004082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P08LogP0 := by
  have hBridge1 : q11EdgeS000G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P08LogP1_exact : (q11EdgeS000G004082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P08LogP1 := by
  have hBridge1 : q11EdgeS000G004082P08LogP1 = N3.frac (132750208527258290403681) (3366029549831421750327649) := rfl
  have hBridge2 : q11EdgeS000G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt4 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge8 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge10 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132750208527258290403681 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1 * 3366029549831421750327649 := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogP0 * (q11EdgeS000G004082P08LogY ^ 2)) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132750208527258290403681 : Int) * 3366029549831421750327649 = (132750208527258290403681 : Int) * 3366029549831421750327649 := rfl
  have hBridge19 : (q11EdgeS000G004082P08LogP0 * (q11EdgeS000G004082P08LogY ^ 2)) = q11EdgeS000G004082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 0 q11EdgeS000G004082P08LogP0 q11EdgeS000G004082P08LogP1 q11EdgeS000G004082P08LogP0_exact hBridge19
theorem q11EdgeS000G004082P08LogP2_exact : (q11EdgeS000G004082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P08LogP2 := by
  have hBridge1 : q11EdgeS000G004082P08LogP2 = N3.frac (17622617864030559719627418230708407693938349761) (11330154930338323760259596058318493510038853867201) := rfl
  have hBridge2 : q11EdgeS000G004082P08LogP1 = N3.frac (132750208527258290403681) (3366029549831421750327649) := rfl
  have hBridge3 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt4 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge8 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge10 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge9.trans hBridge8
  have hInt11 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11330154930338323760259596058318493510038853867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132750208527258290403681 : Int) * (132750208527258290403681 : Int) * (11330154930338323760259596058318493510038853867201 : Int) = (17622617864030559719627418230708407693938349761 : Int) * 3366029549831421750327649 * 3366029549831421750327649 := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogP1 * (q11EdgeS000G004082P08LogY ^ 2)) = N3.frac (17622617864030559719627418230708407693938349761) (11330154930338323760259596058318493510038853867201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11330154930338323760259596058318493510038853867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11330154930338323760259596058318493510038853867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17622617864030559719627418230708407693938349761 : Int) * 11330154930338323760259596058318493510038853867201 = (17622617864030559719627418230708407693938349761 : Int) * 11330154930338323760259596058318493510038853867201 := rfl
  have hBridge19 : (q11EdgeS000G004082P08LogP1 * (q11EdgeS000G004082P08LogY ^ 2)) = q11EdgeS000G004082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 1 q11EdgeS000G004082P08LogP1 q11EdgeS000G004082P08LogP2 q11EdgeS000G004082P08LogP1_exact hBridge19
theorem q11EdgeS000G004082P08LogP3_exact : (q11EdgeS000G004082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P08LogP3 := by
  have hBridge1 : q11EdgeS000G004082P08LogP3 = N3.frac (2339406196246243888563082880112885460336172618068878674703495659870241) (38137636299686971587827923408696011658781070575483630452682243452484540449) := rfl
  have hBridge2 : q11EdgeS000G004082P08LogP2 = N3.frac (17622617864030559719627418230708407693938349761) (11330154930338323760259596058318493510038853867201) := rfl
  have hBridge3 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt4 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge8 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge10 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge9.trans hBridge8
  have hInt11 : (11330154930338323760259596058318493510038853867201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38137636299686971587827923408696011658781070575483630452682243452484540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17622617864030559719627418230708407693938349761 : Int) * (132750208527258290403681 : Int) * (38137636299686971587827923408696011658781070575483630452682243452484540449 : Int) = (2339406196246243888563082880112885460336172618068878674703495659870241 : Int) * 11330154930338323760259596058318493510038853867201 * 3366029549831421750327649 := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogP2 * (q11EdgeS000G004082P08LogY ^ 2)) = N3.frac (2339406196246243888563082880112885460336172618068878674703495659870241) (38137636299686971587827923408696011658781070575483630452682243452484540449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38137636299686971587827923408696011658781070575483630452682243452484540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38137636299686971587827923408696011658781070575483630452682243452484540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2339406196246243888563082880112885460336172618068878674703495659870241 : Int) * 38137636299686971587827923408696011658781070575483630452682243452484540449 = (2339406196246243888563082880112885460336172618068878674703495659870241 : Int) * 38137636299686971587827923408696011658781070575483630452682243452484540449 := rfl
  have hBridge19 : (q11EdgeS000G004082P08LogP2 * (q11EdgeS000G004082P08LogY ^ 2)) = q11EdgeS000G004082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 2 q11EdgeS000G004082P08LogP2 q11EdgeS000G004082P08LogP3 q11EdgeS000G004082P08LogP2_exact hBridge19
theorem q11EdgeS000G004082P08LogP4_exact : (q11EdgeS000G004082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P08LogP4 := by
  have hBridge1 : q11EdgeS000G004082P08LogP4 = N3.frac (310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121) (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401) := rfl
  have hBridge2 : q11EdgeS000G004082P08LogP3 = N3.frac (2339406196246243888563082880112885460336172618068878674703495659870241) (38137636299686971587827923408696011658781070575483630452682243452484540449) := rfl
  have hBridge3 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt4 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge8 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge10 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge9.trans hBridge8
  have hInt11 : (38137636299686971587827923408696011658781070575483630452682243452484540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339406196246243888563082880112885460336172618068878674703495659870241 : Int) * (132750208527258290403681 : Int) * (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 : Int) = (310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121 : Int) * 38137636299686971587827923408696011658781070575483630452682243452484540449 * 3366029549831421750327649 := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogP3 * (q11EdgeS000G004082P08LogY ^ 2)) = N3.frac (310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121) (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121 : Int) * 128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 = (310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121 : Int) * 128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 := rfl
  have hBridge19 : (q11EdgeS000G004082P08LogP3 * (q11EdgeS000G004082P08LogY ^ 2)) = q11EdgeS000G004082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 3 q11EdgeS000G004082P08LogP3 q11EdgeS000G004082P08LogP4 q11EdgeS000G004082P08LogP3_exact hBridge19
theorem q11EdgeS000G004082P08LogP5_exact : (q11EdgeS000G004082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P08LogP5 := by
  have hBridge1 : q11EdgeS000G004082P08LogP5 = N3.frac (41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401) (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249) := rfl
  have hBridge2 : q11EdgeS000G004082P08LogP4 = N3.frac (310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121) (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401) := rfl
  have hBridge3 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt4 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge8 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge10 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge9.trans hBridge8
  have hInt11 : (128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310556660381649007018050877769826224015431519882111117655439958051166136688714723019968757121 : Int) * (132750208527258290403681 : Int) * (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 : Int) = (41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401 : Int) * 128372410745469826140597263686687886135009823387232335158254743888983739696401350354016472943574401 * 3366029549831421750327649 := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogP4 * (q11EdgeS000G004082P08LogY ^ 2)) = N3.frac (41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401) (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401 : Int) * 432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 = (41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401 : Int) * 432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 := rfl
  have hBridge19 : (q11EdgeS000G004082P08LogP4 * (q11EdgeS000G004082P08LogY ^ 2)) = q11EdgeS000G004082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 4 q11EdgeS000G004082P08LogP4 q11EdgeS000G004082P08LogP5 q11EdgeS000G004082P08LogP4_exact hBridge19
theorem q11EdgeS000G004082P08LogP6_exact : (q11EdgeS000G004082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P08LogP6 := by
  have hBridge1 : q11EdgeS000G004082P08LogP6 = N3.frac (5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081) (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601) := rfl
  have hBridge2 : q11EdgeS000G004082P08LogP5 = N3.frac (41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401) (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249) := rfl
  have hBridge3 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hInt4 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge8 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge10 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge9.trans hBridge8
  have hInt11 : (432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41226461425192838890944539818586965109874514334640963069788447625330158853978558176014025043283642004467790933362401 : Int) * (132750208527258290403681 : Int) * (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 : Int) = (5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081 : Int) * 432105327952348167112921437508289668755528515770545512303010528576612416890858909415529171502316144951692572078110958913249 * 3366029549831421750327649 := rfl
  have hBridge15 : (q11EdgeS000G004082P08LogP5 * (q11EdgeS000G004082P08LogY ^ 2)) = N3.frac (5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081) (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081 : Int) * 1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 = (5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081 : Int) * 1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 := rfl
  have hBridge19 : (q11EdgeS000G004082P08LogP5 * (q11EdgeS000G004082P08LogY ^ 2)) = q11EdgeS000G004082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08LogY ^ 2) 5 q11EdgeS000G004082P08LogP5 q11EdgeS000G004082P08LogP6 q11EdgeS000G004082P08LogP5_exact hBridge19
def q11EdgeS000G004082P08LogPositive : QI := ⟨((79884331001 : Rat) / 274877906944), ((79884331857 : Rat) / 274877906944)⟩
theorem q11EdgeS000G004082P08LogPositive_exact : logPos q11EdgeS000G004082P08LogArgument q11EdgeS000G004082P08LogK = q11EdgeS000G004082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P08LogArgument q11EdgeS000G004082P08LogK q11EdgeS000G004082P08LogDown q11EdgeS000G004082P08LogUp q11EdgeS000G004082P08LogY q11EdgeS000G004082P08LogH0 q11EdgeS000G004082P08LogP6 q11EdgeS000G004082P08LogPositive
    q11EdgeS000G004082P08LogDown_exact q11EdgeS000G004082P08LogUp_exact q11EdgeS000G004082P08LogY_exact q11EdgeS000G004082P08LogH0_exact q11EdgeS000G004082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P08LogDown = N3.frac (735162607567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P08LogUp = N3.frac (45947662973) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G004082P08LogY = N3.frac (-364349020209) (1834674235343) := rfl
  have hBridge7 : q11EdgeS000G004082P08LogH0 = N3.frac (168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788) (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865) := rfl
  have hBridge8 : q11EdgeS000G004082P08LogP6 = N3.frac (5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081) (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735162607567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735162607566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834674235343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834674235342 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364349020209 : Int) * 1 < (0 : Int) * 1834674235343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364349020208 rfl
  have hBridge16 : q11EdgeS000G004082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082P08LogY) = N3.frac (364349020209) (1834674235343) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364349020209) (1834674235343))
  have hInt18 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364349020209 : Int) * (168600793705155812590305029768782743648929195831388418331599913716691059581031785823093505186688482583698805144339258100859788 : Int) * (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 : Int) = (-61429533992933255148958863928700570463074169973180657387228643026065327167898973205929655220161408258675620489504017511742229858287455692 : Int) * 1834674235343 * 166360551261654044338474753440691522470878478571660022236659053501995780502980680124978731028391715806401640250072719181600865 := rfl
  have hBridge22 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0) = N3.frac (-61429533992933255148958863928700570463074169973180657387228643026065327167898973205929655220161408258675620489504017511742229858287455692) (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61429533992933255148958863928700570463074169973180657387228643026065327167898973205929655220161408258675620489504017511742229858287455692 : Int) * (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 : Int) = (-122859067985866510297917727857401140926148339946361314774457286052130654335797946411859310440322816517351240979008035023484459716574911384 : Int) * 1 * 305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) = N3.frac (-122859067985866510297917727857401140926148339946361314774457286052130654335797946411859310440322816517351240979008035023484459716574911384) (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668495702186313127257749745354345376532995567477813181295148962609625849261722832534708580629152852911234750062456499865617738269368238646618908749268622944143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364349020209 : Int) * (5472821351035319373323855305849886830345040850451672658017270711511690826200105794023960572296704682481062887450016567737133813324957398081 : Int) * (2668495702186313127257749745354345376532995567477813181295148962609625849261722832534708580629152852911234750062456499865617738269368238646618908749268622944143 : Int) = (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929 : Int) * 1834674235343 * 1454479302527201362530127686677036471274570473177564140696206191804305316073098998483311465999508637604758910981286110119182331297353559342717121601 := rfl
  have hBridge32 : ((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) = N3.frac (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929) (2668495702186313127257749745354345376532995567477813181295148962609625849261722832534708580629152852911234750062456499865617738269368238646618908749268622944143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834674235343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364349020209 : Int) * (-364349020209 : Int) * (3366029549831421750327649 : Int) = (132750208527258290403681 : Int) * 1834674235343 * 1834674235343 := rfl
  have hBridge37 : (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) = N3.frac (132750208527258290403681) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082P08LogY ^ 2) = (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogY) := pow_two q11EdgeS000G004082P08LogY
  have hBridge39 : (q11EdgeS000G004082P08LogY ^ 2) = N3.frac (132750208527258290403681) (3366029549831421750327649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3366029549831421750327649 - (132750208527258290403681 : Int) * 1) * (3366029549831421750327649 : Int) = (3233279341304163459923968 : Int) * 1 * 3366029549831421750327649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2)) = N3.frac (3233279341304163459923968) (3366029549831421750327649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2668495702186313127257749745354345376532995567477813181295148962609625849261722832534708580629152852911234750062456499865617738269368238646618908749268622944143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3366029549831421750327649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2563254985883906661447178765642136170558883218004939904326581122475170582931225349854217287677878993677812226681667966957810423447454354689204888115135408766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233279341304163459923968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929 : Int) * 3366029549831421750327649 * (2563254985883906661447178765642136170558883218004939904326581122475170582931225349854217287677878993677812226681667966957810423447454354689204888115135408766976 : Int) = (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929 : Int) * 2668495702186313127257749745354345376532995567477813181295148962609625849261722832534708580629152852911234750062456499865617738269368238646618908749268622944143 * (3233279341304163459923968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))) = N3.frac (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929) (2563254985883906661447178765642136170558883218004939904326581122475170582931225349854217287677878993677812226681667966957810423447454354689204888115135408766976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2563254985883906661447178765642136170558883218004939904326581122475170582931225349854217287677878993677812226681667966957810423447454354689204888115135408766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929 : Int) * (1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 : Int) = (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929 : Int) * 1 * 2563254985883906661447178765642136170558883218004939904326581122475170582931225349854217287677878993677812226681667966957810423447454354689204888115135408766976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2)))) = N3.frac (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929) (1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G004082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G004082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G004082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((45947662973 : Int) * 1099511627776 - (735162607567 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G004082P08LogUp - q11EdgeS000G004082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735162607567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735162607567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735162607567 : Int) = (1 : Int) * 1099511627776 * (735162607567 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082P08LogUp - q11EdgeS000G004082P08LogDown) / q11EdgeS000G004082P08LogDown) = N3.frac (1) (735162607567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122859067985866510297917727857401140926148339946361314774457286052130654335797946411859310440322816517351240979008035023484459716574911384 : Int) * 1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 - (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929 : Int) * 305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695) * (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) = (-198618843972989535821834647154334983996073168276656097249844295204922014230565707516060013848671840490412014959839805152369689473887413213841468508519258314113521 : Int) * 305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 * 1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) = N3.frac (-198618843972989535821834647154334983996073168276656097249844295204922014230565707516060013848671840490412014959839805152369689473887413213841468508519258314113521) (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-198618843972989535821834647154334983996073168276656097249844295204922014230565707516060013848671840490412014959839805152369689473887413213841468508519258314113521 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880) * (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 : Int) = (13675537307970860957974091982953716305645330230648790048600547009728321958947616661913368055720824858552703565303989600049155188152420750316340806621203590113842666414475586271 : Int) * 493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) + ((q11EdgeS000G004082P08LogK : Rat) * L2.lo)) = N3.frac (13675537307970860957974091982953716305645330230648790048600547009728321958947616661913368055720824858552703565303989600049155188152420750316340806621203590113842666414475586271) (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122859067985866510297917727857401140926148339946361314774457286052130654335797946411859310440322816517351240979008035023484459716574911384 : Int) * 1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 + (1994017097028614261423942572332892292669748243264147028053787312339596849774942252624774001985951259901397710239325978915841785150872136517478326818929 : Int) * 305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695) * (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) = (-198618842437596371109801665857899203299746102920949949936451083603505783729076133189354479327595858961229544835763568268088685708689238647669923390060946663538191 : Int) * 305217417177215087714094586543711177290401474658935562127204825566772234918718547240597431023653039220185695950143137364648335748502371695 * 1281627492941953330723589382821068085279441609002469952163290561237585291465612674927108643838939496838906113340833983478905211723727177344602444057567704383488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) = N3.frac (-198618842437596371109801665857899203299746102920949949936451083603505783729076133189354479327595858961229544835763568268088685708689238647669923390060946663538191) (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735162607567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-198618842437596371109801665857899203299746102920949949936451083603505783729076133189354479327595858961229544835763568268088685708689238647669923390060946663538191 : Int) * 735162607567 + (1 : Int) * 493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880) * (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) = (-198618842436925190911429453409597221784248691756312800635525489494829830619212365425767035933738836492238463565541896379626419124881238530636632961947814587137551 : Int) * 493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 * 735162607567 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) + ((q11EdgeS000G004082P08LogUp - q11EdgeS000G004082P08LogDown) / q11EdgeS000G004082P08LogDown)) = N3.frac (-198618842436925190911429453409597221784248691756312800635525489494829830619212365425767035933738836492238463565541896379626419124881238530636632961947814587137551) (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-198618842436925190911429453409597221784248691756312800635525489494829830619212365425767035933738836492238463565541896379626419124881238530636632961947814587137551 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880) * (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 : Int) = (13675537454461372366865638263768880322765029559331633049694544080952356701582982048530022285089727530177887454900537726176994200550415341728333266212599796993805772661630162209 : Int) * 493426584782652032328581912386111212832585019465950931582866866076470337214260879846936827877991706282978853636221083639378506513634963277671940962163566187642880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) + ((q11EdgeS000G004082P08LogUp - q11EdgeS000G004082P08LogDown) / q11EdgeS000G004082P08LogDown)) + ((q11EdgeS000G004082P08LogK : Rat) * L2.hi)) = N3.frac (13675537454461372366865638263768880322765029559331633049694544080952356701582982048530022285089727530177887454900537726176994200550415341728333266212599796993805772661630162209) (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319537324004 : Int) * 47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 ≤ (13675537307970860957974091982953716305645330230648790048600547009728321958947616661913368055720824858552703565303989600049155188152420750316340806621203590113842666414475586271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23545100310280301749139628647739325277528105246887089408394556801553218943691654719895759101343800498015219510047674250861377254983516836902397073016160547740217350239127863296 rfl
  have hInt115 : (13675537307970860957974091982953716305645330230648790048600547009728321958947616661913368055720824858552703565303989600049155188152420750316340806621203590113842666414475586271 : Int) * 1099511627776 < ((319537324004 : Int)+1) * 47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23511725783646321817352634420088968792962256869540421004095035376454892744374911732792155544613355328837469626097067154566413054315471817965913947087634140259782649760872136703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) + ((q11EdgeS000G004082P08LogK : Rat) * L2.lo))) = N3.frac (319537324004) 1099511627776 := root129_rdn_cert (319537324004 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319537327428 : Int)-1) * 47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 < (13675537454461372366865638263768880322765029559331633049694544080952356701582982048530022285089727530177887454900537726176994200550415341728333266212599796993805772661630162209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16050033728491004710842936119192461904785734891828616020235580129174734955239744213520967663520550986892008556140671862530426885989210715447722528867228712374379708116509917183 rfl
  have hInt119 : (13675537454461372366865638263768880322765029559331633049694544080952356701582982048530022285089727530177887454900537726176994200550415341728333266212599796993805772661630162209 : Int) * 1099511627776 ≤ (319537327428 : Int) * 47056826093926623566492263067828294070490362116427510412489592178008111688066566452687914645957155826852689136144741405427790309298988654868311020103794688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31006792365435618855649326948635832165704627224598894392254012048833376732826822239166946982436604839960680580004069542897363423309777939420588491236565975625620291883490082816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) + ((q11EdgeS000G004082P08LogUp - q11EdgeS000G004082P08LogDown) / q11EdgeS000G004082P08LogDown)) + ((q11EdgeS000G004082P08LogK : Rat) * L2.hi))) = N3.frac (319537327428) 1099511627776 := root129_rup_cert (319537327428 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082P08LogPositive.lo = N3.frac (79884331001) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G004082P08LogPositive.hi = N3.frac (79884331857) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319537324004 : Int) * 274877906944 = (79884331001 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) + ((q11EdgeS000G004082P08LogK : Rat) * L2.lo))) = q11EdgeS000G004082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319537327428 : Int) * 274877906944 = (79884331857 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082P08LogY * q11EdgeS000G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P08LogY) * q11EdgeS000G004082P08LogP6) / ((1 : Rat) - (q11EdgeS000G004082P08LogY ^ 2))))) + ((q11EdgeS000G004082P08LogUp - q11EdgeS000G004082P08LogDown) / q11EdgeS000G004082P08LogDown)) + ((q11EdgeS000G004082P08LogK : Rat) * L2.hi))) = q11EdgeS000G004082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082P08LogValue : QI := ⟨((79884331001 : Rat) / 274877906944), ((79884331857 : Rat) / 274877906944)⟩
theorem q11EdgeS000G004082P08LogValue_exact : logI q11EdgeS000G004082P08LogArgument = q11EdgeS000G004082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P08LogArgument q11EdgeS000G004082P08LogK q11EdgeS000G004082P08LogPositive q11EdgeS000G004082P08LogValue q11EdgeS000G004082P08LogK_exact q11EdgeS000G004082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P08LogArgument = N3.frac (3343212134195952523766592308568232022881) (2500059563580582286823785467222025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt7 : (0 : Int) * 2500059563580582286823785467222025000000 < (3343212134195952523766592308568232022881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3343212134195952523766592308568232022880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P08LogPositive.lo = N3.frac (79884331001) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G004082P08LogPositive.hi = N3.frac (79884331857) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G004082P08LogValue.lo = N3.frac (79884331001) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G004082P08LogValue.hi = N3.frac (79884331857) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79884331001 : Int) * 274877906944 = (79884331001 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G004082P08LogPositive.lo = q11EdgeS000G004082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79884331857 : Int) * 274877906944 = (79884331857 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G004082P08LogPositive.hi = q11EdgeS000G004082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P08AtanMagnitude : Rat := ((57819165995712285391 : Rat) / 395193315000000000)
def q11EdgeS000G004082P08AtanReduced : Rat := ((395193315000000000 : Rat) / 57819165995712285391)
def q11EdgeS000G004082P08AtanRatio : Rat := ((395193315000000000 : Rat) / 57819165995712285391)
def q11EdgeS000G004082P08AtanDown : Rat := ((7515148957 : Rat) / 1099511627776)
def q11EdgeS000G004082P08AtanUp : Rat := ((3757574479 : Rat) / 549755813888)
def q11EdgeS000G004082P08AtanIndex : Nat := 0
theorem q11EdgeS000G004082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P08AtanArgument = q11EdgeS000G004082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P08AtanArgument = N3.frac (57819165995712285391) (395193315000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (0 : Int) * 395193315000000000 ≤ (57819165995712285391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57819165995712285391 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P08AtanMagnitude = N3.frac (57819165995712285391) (395193315000000000) := rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57819165995712285391 : Int) * 395193315000000000 = (57819165995712285391 : Int) * 395193315000000000 := rfl
  have hBridge11 : q11EdgeS000G004082P08AtanArgument = q11EdgeS000G004082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P08AtanMagnitude = q11EdgeS000G004082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P08AtanMagnitude = N3.frac (57819165995712285391) (395193315000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt5 : (1 : Int) * 395193315000000000 < (57819165995712285391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57423972680712285390 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (395193315000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 395193315000000000 * (57819165995712285391 : Int) = (395193315000000000 : Int) * 1 * (57819165995712285391 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P08AtanMagnitude) = N3.frac (395193315000000000) (57819165995712285391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P08AtanReduced = N3.frac (395193315000000000) (57819165995712285391) := rfl
  have hInt14 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (395193315000000000 : Int) * 57819165995712285391 = (395193315000000000 : Int) * 57819165995712285391 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P08AtanMagnitude) = q11EdgeS000G004082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P08AtanIndex_exact : atIdx q11EdgeS000G004082P08AtanReduced = q11EdgeS000G004082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P08AtanReduced = N3.frac (395193315000000000) (57819165995712285391) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (57819165995712285391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57819165995712285390 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (395193315000000000 : Int) * 8 < (1 : Int) * 57819165995712285391 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54657619475712285390 rfl
  have hBridge13 : q11EdgeS000G004082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P08AtanIndex]
theorem q11EdgeS000G004082P08AtanRatio_exact : (q11EdgeS000G004082P08AtanReduced - (q11EdgeS000G004082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P08AtanReduced * ((q11EdgeS000G004082P08AtanIndex : Rat) / 4)) = q11EdgeS000G004082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P08AtanReduced = N3.frac (395193315000000000) (57819165995712285391) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((395193315000000000 : Int) * 1 - (0 : Int) * 57819165995712285391) * (57819165995712285391 : Int) = (395193315000000000 : Int) * 57819165995712285391 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P08AtanReduced - ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (395193315000000000) (57819165995712285391) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395193315000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57819165995712285391 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P08AtanReduced * ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P08AtanReduced * ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (395193315000000000 : Int) * 1 * (57819165995712285391 : Int) = (395193315000000000 : Int) * 57819165995712285391 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P08AtanReduced - ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P08AtanReduced * ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (395193315000000000) (57819165995712285391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P08AtanRatio = N3.frac (395193315000000000) (57819165995712285391) := rfl
  have hInt35 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (57819165995712285391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (395193315000000000 : Int) * 57819165995712285391 = (395193315000000000 : Int) * 57819165995712285391 := rfl
  have hBridge38 : ((q11EdgeS000G004082P08AtanReduced - ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P08AtanReduced * ((q11EdgeS000G004082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P08AtanDown_exact : rdn q11EdgeS000G004082P08AtanRatio = q11EdgeS000G004082P08AtanDown := by
  have hBridge1 : q11EdgeS000G004082P08AtanRatio = N3.frac (395193315000000000) (57819165995712285391) := rfl
  have hInt2 : 0 < (57819165995712285391 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7515148957 : Int) * 57819165995712285391 ≤ (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34556469411740012813 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 < ((7515148957 : Int)+1) * 57819165995712285391 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23262696583972272577 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P08AtanRatio) = N3.frac (7515148957) 1099511627776 := root129_rdn_cert (7515148957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7515148957 : Int) * 1099511627776 = (7515148957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P08AtanRatio) = q11EdgeS000G004082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P08AtanUp_exact : rup q11EdgeS000G004082P08AtanRatio = q11EdgeS000G004082P08AtanUp := by
  have hBridge1 : q11EdgeS000G004082P08AtanRatio = N3.frac (395193315000000000) (57819165995712285391) := rfl
  have hInt2 : 0 < (57819165995712285391 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7515148958 : Int)-1) * 57819165995712285391 < (395193315000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34556469411740012812 rfl
  have hInt4 : (395193315000000000 : Int) * 1099511627776 ≤ (7515148958 : Int) * 57819165995712285391 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23262696583972272578 rfl
  have hBridge5 : (rup q11EdgeS000G004082P08AtanRatio) = N3.frac (7515148958) 1099511627776 := root129_rup_cert (7515148958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P08AtanUp = N3.frac (3757574479) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7515148958 : Int) * 549755813888 = (3757574479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P08AtanRatio) = q11EdgeS000G004082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P08AtanH0 : Rat := ((8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G004082P08AtanH1 : Rat := ((2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G004082P08AtanH2 : Rat := ((1224384159132555911222520786824169703620649048545557846781589657483185601213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G004082P08AtanH3 : Rat := ((144683404962761972347321486449157168109611079235439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082P08AtanH4 : Rat := ((13297675718586307838077295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P08AtanP1 : Rat := ((56477463845898187849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082P08AtanP2 : Rat := ((3189703922464736927561638380222091246801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082P08AtanP3 : Rat := ((180146387960121816418864280467274978253141973689090918321049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082P08AtanP4 : Rat := ((10174211112986928485299156088119694881060821504286284977234312166665622692733601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082P08AtanP5 : Rat := ((574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082P08AtanP6 : Rat := ((32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082P08AtanH6_exact : hsum (-q11EdgeS000G004082P08AtanDown ^ 2) 6 0 = q11EdgeS000G004082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge8 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (-56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P08AtanH5_exact : hsum (-q11EdgeS000G004082P08AtanDown ^ 2) 5 1 = q11EdgeS000G004082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge8 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (-56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-56477463845898187849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH6)) = q11EdgeS000G004082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P08AtanDown ^ 2) 5 0 q11EdgeS000G004082P08AtanH6 q11EdgeS000G004082P08AtanH5 q11EdgeS000G004082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f7c868f070d3af2 : q11EdgeS000G004082P08AtanH4 = N3.frac (13297675718586307838077295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanH4_exact : hsum (-q11EdgeS000G004082P08AtanDown ^ 2) 4 2 = q11EdgeS000G004082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge8 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (-56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P08AtanH4 = N3.frac (13297675718586307838077295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f7c868f070d3af2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-56477463845898187849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-56477463845898187849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH5) = N3.frac (-56477463845898187849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-56477463845898187849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297675718586307838077295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH5)) = N3.frac (13297675718586307838077295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297675718586307838077295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297675718586307838077295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH5)) = q11EdgeS000G004082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P08AtanDown ^ 2) 4 1 q11EdgeS000G004082P08AtanH5 q11EdgeS000G004082P08AtanH4 q11EdgeS000G004082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e3681bd14691fa4 : q11EdgeS000G004082P08AtanH3 = N3.frac (144683404962761972347321486449157168109611079235439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanH3_exact : hsum (-q11EdgeS000G004082P08AtanDown ^ 2) 3 3 = q11EdgeS000G004082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge8 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (-56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P08AtanH3 = N3.frac (144683404962761972347321486449157168109611079235439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e3681bd14691fa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P08AtanH4 = N3.frac (13297675718586307838077295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f7c868f070d3af2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-56477463845898187849 : Int) * (13297675718586307838077295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-751018999630936406187427107835833760891788455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH4) = N3.frac (-751018999630936406187427107835833760891788455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-751018999630936406187427107835833760891788455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683404962761972347321486449157168109611079235439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH4)) = N3.frac (144683404962761972347321486449157168109611079235439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683404962761972347321486449157168109611079235439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683404962761972347321486449157168109611079235439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH4)) = q11EdgeS000G004082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P08AtanDown ^ 2) 3 2 q11EdgeS000G004082P08AtanH4 q11EdgeS000G004082P08AtanH3 q11EdgeS000G004082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3facc5610c8c87e : q11EdgeS000G004082P08AtanH2 = N3.frac (1224384159132555911222520786824169703620649048545557846781589657483185601213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanH2_exact : hsum (-q11EdgeS000G004082P08AtanDown ^ 2) 2 4 = q11EdgeS000G004082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge8 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (-56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P08AtanH2 = N3.frac (1224384159132555911222520786824169703620649048545557846781589657483185601213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3facc5610c8c87e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P08AtanH3 = N3.frac (144683404962761972347321486449157168109611079235439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e3681bd14691fa4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-56477463845898187849 : Int) * (144683404962761972347321486449157168109611079235439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-8171351772885835740876238134565569559458397849218239336688002519980711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH3) = N3.frac (-8171351772885835740876238134565569559458397849218239336688002519980711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-8171351772885835740876238134565569559458397849218239336688002519980711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224384159132555911222520786824169703620649048545557846781589657483185601213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH3)) = N3.frac (1224384159132555911222520786824169703620649048545557846781589657483185601213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224384159132555911222520786824169703620649048545557846781589657483185601213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224384159132555911222520786824169703620649048545557846781589657483185601213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH3)) = q11EdgeS000G004082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P08AtanDown ^ 2) 2 3 q11EdgeS000G004082P08AtanH3 q11EdgeS000G004082P08AtanH2 q11EdgeS000G004082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b1f2003de55af8c5 : q11EdgeS000G004082P08AtanH1 = N3.frac (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanH1_exact : hsum (-q11EdgeS000G004082P08AtanDown ^ 2) 1 5 = q11EdgeS000G004082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge8 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (-56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P08AtanH1 = N3.frac (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1f2003de55af8c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P08AtanH2 = N3.frac (1224384159132555911222520786824169703620649048545557846781589657483185601213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3facc5610c8c87e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-56477463845898187849 : Int) * (1224384159132555911222520786824169703620649048545557846781589657483185601213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-69150112080899380012751891587396187714254960761971391407860310673038376075187264872806276260837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH2) = N3.frac (-69150112080899380012751891587396187714254960761971391407860310673038376075187264872806276260837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-69150112080899380012751891587396187714254960761971391407860310673038376075187264872806276260837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH2)) = N3.frac (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH2)) = q11EdgeS000G004082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P08AtanDown ^ 2) 1 4 q11EdgeS000G004082P08AtanH2 q11EdgeS000G004082P08AtanH1 q11EdgeS000G004082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4817e8bc2474e34b : q11EdgeS000G004082P08AtanH0 = N3.frac (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanH0_exact : hsum (-q11EdgeS000G004082P08AtanDown ^ 2) 0 6 = q11EdgeS000G004082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge8 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (-56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P08AtanH0 = N3.frac (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4817e8bc2474e34b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P08AtanH1 = N3.frac (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1f2003de55af8c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-56477463845898187849 : Int) * (2466995876376570245786237318734245296178409468361171977897425196723990744900564648011648404135484443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-139329670416037661381189523310463221689394876604186615304157525280517963619320181122021169763496795718147196811431133107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH1) = N3.frac (-139329670416037661381189523310463221689394876604186615304157525280517963619320181122021169763496795718147196811431133107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-139329670416037661381189523310463221689394876604186615304157525280517963619320181122021169763496795718147196811431133107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH1)) = N3.frac (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P08AtanDown ^ 2)) * q11EdgeS000G004082P08AtanH1)) = q11EdgeS000G004082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P08AtanDown ^ 2) 0 5 q11EdgeS000G004082P08AtanH1 q11EdgeS000G004082P08AtanH0 q11EdgeS000G004082P08AtanH1_exact hBridge33
theorem q11EdgeS000G004082P08AtanP0_exact : (q11EdgeS000G004082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_860ce6e9e3adf521 : q11EdgeS000G004082P08AtanP1 = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanP1_exact : (q11EdgeS000G004082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P08AtanP1 = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_860ce6e9e3adf521
  have hBridge2 : q11EdgeS000G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge10 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (56477463845898187849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08AtanP0 * (q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56477463845898187849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (56477463845898187849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P08AtanP0 * (q11EdgeS000G004082P08AtanDown ^ 2)) = q11EdgeS000G004082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08AtanDown ^ 2) 0 q11EdgeS000G004082P08AtanP0 q11EdgeS000G004082P08AtanP1 q11EdgeS000G004082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d791c8f087c99782 : q11EdgeS000G004082P08AtanP2 = N3.frac (3189703922464736927561638380222091246801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanP2_exact : (q11EdgeS000G004082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P08AtanP2 = N3.frac (3189703922464736927561638380222091246801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d791c8f087c99782
  have hBridge2 : q11EdgeS000G004082P08AtanP1 = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_860ce6e9e3adf521
  have hBridge3 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge10 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56477463845898187849 : Int) * (56477463845898187849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3189703922464736927561638380222091246801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08AtanP1 * (q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (3189703922464736927561638380222091246801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3189703922464736927561638380222091246801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3189703922464736927561638380222091246801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P08AtanP1 * (q11EdgeS000G004082P08AtanDown ^ 2)) = q11EdgeS000G004082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08AtanDown ^ 2) 1 q11EdgeS000G004082P08AtanP1 q11EdgeS000G004082P08AtanP2 q11EdgeS000G004082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_01f65d9544e9676e : q11EdgeS000G004082P08AtanP3 = N3.frac (180146387960121816418864280467274978253141973689090918321049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanP3_exact : (q11EdgeS000G004082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P08AtanP3 = N3.frac (180146387960121816418864280467274978253141973689090918321049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01f65d9544e9676e
  have hBridge2 : q11EdgeS000G004082P08AtanP2 = N3.frac (3189703922464736927561638380222091246801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d791c8f087c99782
  have hBridge3 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge10 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3189703922464736927561638380222091246801 : Int) * (56477463845898187849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (180146387960121816418864280467274978253141973689090918321049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08AtanP2 * (q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (180146387960121816418864280467274978253141973689090918321049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180146387960121816418864280467274978253141973689090918321049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (180146387960121816418864280467274978253141973689090918321049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P08AtanP2 * (q11EdgeS000G004082P08AtanDown ^ 2)) = q11EdgeS000G004082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08AtanDown ^ 2) 2 q11EdgeS000G004082P08AtanP2 q11EdgeS000G004082P08AtanP3 q11EdgeS000G004082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdb137889e04ee77 : q11EdgeS000G004082P08AtanP4 = N3.frac (10174211112986928485299156088119694881060821504286284977234312166665622692733601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanP4_exact : (q11EdgeS000G004082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P08AtanP4 = N3.frac (10174211112986928485299156088119694881060821504286284977234312166665622692733601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdb137889e04ee77
  have hBridge2 : q11EdgeS000G004082P08AtanP3 = N3.frac (180146387960121816418864280467274978253141973689090918321049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01f65d9544e9676e
  have hBridge3 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge10 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180146387960121816418864280467274978253141973689090918321049 : Int) * (56477463845898187849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10174211112986928485299156088119694881060821504286284977234312166665622692733601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08AtanP3 * (q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (10174211112986928485299156088119694881060821504286284977234312166665622692733601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10174211112986928485299156088119694881060821504286284977234312166665622692733601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10174211112986928485299156088119694881060821504286284977234312166665622692733601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P08AtanP3 * (q11EdgeS000G004082P08AtanDown ^ 2)) = q11EdgeS000G004082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08AtanDown ^ 2) 3 q11EdgeS000G004082P08AtanP3 q11EdgeS000G004082P08AtanP4 q11EdgeS000G004082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5664465506bdbf92 : q11EdgeS000G004082P08AtanP5 = N3.frac (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanP5_exact : (q11EdgeS000G004082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P08AtanP5 = N3.frac (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5664465506bdbf92
  have hBridge2 : q11EdgeS000G004082P08AtanP4 = N3.frac (10174211112986928485299156088119694881060821504286284977234312166665622692733601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdb137889e04ee77
  have hBridge3 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge10 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10174211112986928485299156088119694881060821504286284977234312166665622692733601 : Int) * (56477463845898187849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08AtanP4 * (q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P08AtanP4 * (q11EdgeS000G004082P08AtanDown ^ 2)) = q11EdgeS000G004082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08AtanDown ^ 2) 4 q11EdgeS000G004082P08AtanP4 q11EdgeS000G004082P08AtanP5 q11EdgeS000G004082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c5c8a9cd6646a512 : q11EdgeS000G004082P08AtanP6 = N3.frac (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanP6_exact : (q11EdgeS000G004082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P08AtanP6 = N3.frac (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c5c8a9cd6646a512
  have hBridge2 : q11EdgeS000G004082P08AtanP5 = N3.frac (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5664465506bdbf92
  have hBridge3 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7515148957 : Int) * (7515148957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (56477463845898187849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P08AtanDown ^ 2) = (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanDown) := pow_two q11EdgeS000G004082P08AtanDown
  have hBridge10 : (q11EdgeS000G004082P08AtanDown ^ 2) = N3.frac (56477463845898187849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (574613640294254816280929327237119378805847604954083502436225356070204420647245419842787826012214249 : Int) * (56477463845898187849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P08AtanP5 * (q11EdgeS000G004082P08AtanDown ^ 2)) = N3.frac (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P08AtanP5 * (q11EdgeS000G004082P08AtanDown ^ 2)) = q11EdgeS000G004082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P08AtanDown ^ 2) 5 q11EdgeS000G004082P08AtanP5 q11EdgeS000G004082P08AtanP6 q11EdgeS000G004082P08AtanP5_exact hBridge19
def q11EdgeS000G004082P08AtanSeries : QI := ⟨((1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Rat) / (45045 * 2 ^ 520)), ((1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082P08AtanShifted : QI := ⟨((1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Rat) / (45045 * 2 ^ 520)), ((1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082P08AtanPositive : QI := ⟨((4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G004082P08AtanValue : QI := ⟨((859796897123 : Rat) / 549755813888), ((214949224281 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_37a77d37ef2de214 : q11EdgeS000G004082P08AtanSeries.lo = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5fa396b043fbce47 : q11EdgeS000G004082P08AtanSeries.hi = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanSeries_exact : atser q11EdgeS000G004082P08AtanRatio = q11EdgeS000G004082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P08AtanRatio q11EdgeS000G004082P08AtanDown q11EdgeS000G004082P08AtanUp q11EdgeS000G004082P08AtanH0 q11EdgeS000G004082P08AtanP6 q11EdgeS000G004082P08AtanSeries
    q11EdgeS000G004082P08AtanDown_exact q11EdgeS000G004082P08AtanUp_exact q11EdgeS000G004082P08AtanH0_exact q11EdgeS000G004082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P08AtanDown = N3.frac (7515148957) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P08AtanUp = N3.frac (3757574479) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082P08AtanH0 = N3.frac (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4817e8bc2474e34b
  have hBridge7 : q11EdgeS000G004082P08AtanP6 = N3.frac (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c5c8a9cd6646a512
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7515148957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7515148957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7515148957 : Int) * (8947356497900722225496378741467125681330741177276655285342930512888063492324735419210599127945914089129686343688758633414733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (67240716853105785322485829506213642213840633930447608068093461631254205412094012890981491799727845819334567363509717976531476053383481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanH0) = N3.frac (67240716853105785322485829506213642213840633930447608068093461631254205412094012890981491799727845819334567363509717976531476053383481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7515148957 : Int) * (32452721095078722537305259902527841550608242751179934342868396970546800961111930699584335579034676291900624369036460401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (243887033089492759509122017547096030092514798227132694096135913881466750962586923557237499860320438601909604774613138477546951757 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanP6) = N3.frac (243887033089492759509122017547096030092514798227132694096135913881466750962586923557237499860320438601909604774613138477546951757) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (243887033089492759509122017547096030092514798227132694096135913881466750962586923557237499860320438601909604774613138477546951757 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (243887033089492759509122017547096030092514798227132694096135913881466750962586923557237499860320438601909604774613138477546951757 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanP6) / (13 : Rat)) = N3.frac (243887033089492759509122017547096030092514798227132694096135913881466750962586923557237499860320438601909604774613138477546951757) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((67240716853105785322485829506213642213840633930447608068093461631254205412094012890981491799727845819334567363509717976531476053383481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (243887033089492759509122017547096030092514798227132694096135913881466750962586923557237499860320438601909604774613138477546951757 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanH0) - ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanP6) / (13 : Rat))) = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((67240716853105785322485829506213642213840633930447608068093461631254205412094012890981491799727845819334567363509717976531476053383481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (243887033089492759509122017547096030092514798227132694096135913881466750962586923557237499860320438601909604774613138477546951757 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1056757503530509566769105580231001639621524546271556345520740024542246909412206248378918744231106005899476860930789876794840367692088747376312217879434939860533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanH0) + ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanP6) / (13 : Rat))) = N3.frac (1056757503530509566769105580231001639621524546271556345520740024542246909412206248378918744231106005899476860930789876794840367692088747376312217879434939860533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3757574479 : Int) * 1099511627776 - (7515148957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082P08AtanUp - q11EdgeS000G004082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1056757503530509566769105580231001639621524546271556345520740024542246909412206248378918744231106005899476860930789876794840367692088747376312217879434939860533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanH0) + ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P08AtanUp - q11EdgeS000G004082P08AtanDown)) = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P08AtanSeries.lo = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37a77d37ef2de214
  have hBridge52 : q11EdgeS000G004082P08AtanSeries.hi = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fa396b043fbce47
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanH0) - ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanP6) / (13 : Rat))) = q11EdgeS000G004082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanH0) + ((q11EdgeS000G004082P08AtanDown * q11EdgeS000G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P08AtanUp - q11EdgeS000G004082P08AtanDown)) = q11EdgeS000G004082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c4565d9ff66350c : q11EdgeS000G004082P08AtanShifted.lo = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd08a7beed6f1da0 : q11EdgeS000G004082P08AtanShifted.hi = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanShifted_exact : atanS q11EdgeS000G004082P08AtanReduced = q11EdgeS000G004082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P08AtanReduced q11EdgeS000G004082P08AtanRatio q11EdgeS000G004082P08AtanIndex q11EdgeS000G004082P08AtanSeries q11EdgeS000G004082P08AtanShifted
    q11EdgeS000G004082P08AtanIndex_exact q11EdgeS000G004082P08AtanRatio_exact q11EdgeS000G004082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P08AtanSeries.lo = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37a77d37ef2de214
  have hBridge5 : q11EdgeS000G004082P08AtanSeries.hi = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fa396b043fbce47
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P08AtanSeries.lo) = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P08AtanSeries.hi) = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P08AtanShifted.lo = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c4565d9ff66350c
  have hBridge17 : q11EdgeS000G004082P08AtanShifted.hi = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd08a7beed6f1da0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P08AtanSeries.lo) = q11EdgeS000G004082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P08AtanSeries.hi) = q11EdgeS000G004082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_476aca3bf2a25f80 : q11EdgeS000G004082P08AtanPositive.lo = N3.frac (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c61e04328cc1520 : q11EdgeS000G004082P08AtanPositive.hi = N3.frac (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P08AtanPositive_exact : atanP q11EdgeS000G004082P08AtanMagnitude = q11EdgeS000G004082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P08AtanMagnitude q11EdgeS000G004082P08AtanReduced q11EdgeS000G004082P08AtanShifted q11EdgeS000G004082P08AtanPositive
    q11EdgeS000G004082P08AtanReduced_exact q11EdgeS000G004082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P08AtanMagnitude = N3.frac (57819165995712285391) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (1 : Int) * 395193315000000000 < (57819165995712285391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57423972680712285390 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P08AtanShifted.lo = N3.frac (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c4565d9ff66350c
  have hBridge24 : q11EdgeS000G004082P08AtanShifted.hi = N3.frac (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd08a7beed6f1da0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1056757503671128730218089450293585686837557722514001948857083650032697634658531118354055086589425194311971856771684280907204129020414201440785758691056780838453 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P08AtanShifted.hi) = N3.frac (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1056757503530509566769105578540864500311339722873340763919364536001119357698176678292696861032541421728749480679134002762819728180855186288243168230034564184523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P08AtanShifted.lo) = N3.frac (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P08AtanPositive.lo = N3.frac (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_476aca3bf2a25f80
  have hBridge46 : q11EdgeS000G004082P08AtanPositive.hi = N3.frac (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c61e04328cc1520
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P08AtanShifted.hi) = q11EdgeS000G004082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P08AtanShifted.lo) = q11EdgeS000G004082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P08AtanValue_exact : atanI q11EdgeS000G004082P08AtanArgument = q11EdgeS000G004082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P08AtanArgument q11EdgeS000G004082P08AtanMagnitude q11EdgeS000G004082P08AtanPositive q11EdgeS000G004082P08AtanValue
    q11EdgeS000G004082P08AtanMagnitude_exact q11EdgeS000G004082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P08AtanArgument = N3.frac (57819165995712285391) (395193315000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395193315000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395193314999999999 rfl
  have hInt7 : (0 : Int) * 395193315000000000 ≤ (57819165995712285391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57819165995712285391 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P08AtanPositive.lo = N3.frac (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_476aca3bf2a25f80
  have hBridge10 : q11EdgeS000G004082P08AtanPositive.hi = N3.frac (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c61e04328cc1520
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719593794246 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297770083540057981829608786004834309311557726644543006550907437615718237882179758053515001989522320675049989916190803435986271633666562616537840410226735040112748749737951232 rfl
  have hInt13 : (4612118545893684607662492104893346688020607217798248982902151274866065300293068811082900253592760955818423548473426128050533313165257000261215337550571911923666676176653811807 : Int) * 1099511627776 < ((1719593794246 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2651227515113576228865273811867149766920415092635654062294589755902088699298791548440823024186884734502183823814328064536217554788521587985205830095042103359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P08AtanPositive.lo) = N3.frac (1719593794246) 1099511627776 := root129_rdn_cert (1719593794246 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719593794248 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 297770099752343767290216090887218103200907987132261627513721489979406429000801611697649839699310006614237278121647278917567020329321706277510065266495055545878453218101428223 rfl
  have hInt17 : (4612118545896366705368753661485414015006054477765618340557056086663569081752415362145653744179943044951741002308465997916270564098067443248242467493172930966736010068730937249 : Int) * 1099511627776 ≤ (1719593794248 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2651227498901290443404666506984765973031064832147935441331775703538400508180169694796688186477097048562996535608871589054636806092866444324233605238773782854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G004082P08AtanPositive.hi) = N3.frac (1719593794248) 1099511627776 := root129_rup_cert (1719593794248 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P08AtanValue.lo = N3.frac (859796897123) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G004082P08AtanValue.hi = N3.frac (214949224281) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719593794246 : Int) * 549755813888 = (859796897123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P08AtanPositive.lo) = q11EdgeS000G004082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719593794248 : Int) * 137438953472 = (214949224281 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P08AtanPositive.hi) = q11EdgeS000G004082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P08 : EV := ⟨⟨((-536549433871 : Rat) / 549755813888), ((-536549432881 : Rat) / 549755813888)⟩, ⟨((79884331001 : Rat) / 549755813888), ((79884331857 : Rat) / 549755813888)⟩, ⟨((859796897123 : Rat) / 549755813888), ((214949224281 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G004082P08AtU_exact : edge q11EdgeS000G004082P08U q11EdgeS000G004082Y = q11EdgeS000G004082P08 := by
  refine q11Edge082_exact q11EdgeS000G004082P08U q11EdgeS000G004082Y q11EdgeS000G004082P08LogArgument q11EdgeS000G004082P08AtanArgument q11EdgeS000G004082P08LogValue q11EdgeS000G004082P08AtanValue q11EdgeS000G004082P08
    q11EdgeS000G004082P08LogArgument_exact q11EdgeS000G004082P08AtanArgument_exact q11EdgeS000G004082P08LogValue_exact q11EdgeS000G004082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P08U = N3.frac (57819165995712285391) (50000595632258045000) := rfl
  have hBridge5 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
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
  have hInt17 : 0 < (50000595632258045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000595632258044999 rfl
  have hInt18 : (0 : Int) * 50000595632258045000 ≤ (57819165995712285391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57819165995712285391 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P08LogValue.lo = N3.frac (79884331001) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G004082P08LogValue.hi = N3.frac (79884331857) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79884331001 : Int) * (549755813888 : Int) = (79884331001 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.lo) = N3.frac (79884331001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79884331857 : Int) * (549755813888 : Int) = (79884331857 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.hi) = N3.frac (79884331857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P08AtanValue.lo = N3.frac (859796897123) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G004082P08AtanValue.hi = N3.frac (214949224281) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79884331001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469871482887 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.lo) - (1 : Rat)) = N3.frac (-469871482887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57819165995712285391 : Int) * (-469871482887 : Int) * (27488118146696799476210728960000 : Int) = (-27167577265694937420472916603817 : Int) * 50000595632258045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.lo) - (1 : Rat))) = N3.frac (-27167577265694937420472916603817) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (859796897123 : Int) * (85900369208427498363158528 : Int) = (1061831206252351039828125 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.lo) = N3.frac (1061831206252351039828125) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-27167577265694937420472916603817 : Int) * 85900369208427498363158528 + (1061831206252351039828125 : Int) * 27488118146696799476210728960000) * (27488118146696799476210728960000 : Int) = (-26827791279694185087727916603817 : Int) * 27488118146696799476210728960000 * 85900369208427498363158528 := rfl
  have hBridge57 : ((q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.lo)) = N3.frac (-26827791279694185087727916603817) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79884331857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469871482031 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.hi) - (1 : Rat)) = N3.frac (-469871482031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1616948126276282322130042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (57819165995712285391 : Int) * (-469871482031 : Int) * (1616948126276282322130042880000 : Int) = (-1598092777423631254596658841713 : Int) * 50000595632258045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1598092777423631254596658841713) (1616948126276282322130042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21475092302106874590789632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (214949224281 : Int) * (21475092302106874590789632 : Int) = (265457801563396504734375 : Int) * 10000119126451609 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.hi) = N3.frac (265457801563396504734375) (21475092302106874590789632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1616948126276282322130042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21475092302106874590789632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1598092777423631254596658841713 : Int) * 21475092302106874590789632 + (265457801563396504734375 : Int) * 1616948126276282322130042880000) * (27488118146696799476210728960000 : Int) = (-26827791230200583802083200309121 : Int) * 1616948126276282322130042880000 * 21475092302106874590789632 := rfl
  have hBridge77 : ((q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.hi)) = N3.frac (-26827791230200583802083200309121) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27488118146696799476210728960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1073098867742 : Int) * 27488118146696799476210728960000 ≤ (-26827791279694185087727916603817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7327434007404965108441843499008 rfl
  have hInt80 : (-26827791279694185087727916603817 : Int) * 1099511627776 < ((-1073098867742 : Int)+1) * 27488118146696799476210728960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20160684139291834367768885460991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.lo))) = N3.frac (-1073098867742) 1099511627776 := root129_rdn_cert (-1073098867742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27488118146696799476210728960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1073098865762 : Int)-1) * 27488118146696799476210728960000 < (-26827791230200583802083200309121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27131735769987156482319506735103 rfl
  have hInt84 : (-26827791230200583802083200309121 : Int) * 1099511627776 ≤ (-1073098865762 : Int) * 27488118146696799476210728960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356382376709642993891222224896 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.hi))) = N3.frac (-1073098865762) 1099511627776 := root129_rup_cert (-1073098865762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P08.g.lo = N3.frac (-536549433871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1073098867742 : Int) * 549755813888 = (-536549433871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.lo))) = q11EdgeS000G004082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P08.g.hi = N3.frac (-536549432881) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1073098865762 : Int) * 549755813888 = (-536549432881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P08AtanValue.hi))) = q11EdgeS000G004082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P08.l.lo = N3.frac (79884331001) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79884331001 : Int) * 549755813888 = (79884331001 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.lo) = q11EdgeS000G004082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P08.l.hi = N3.frac (79884331857) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79884331857 : Int) * 549755813888 = (79884331857 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P08LogValue.hi) = q11EdgeS000G004082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P08.a.lo = N3.frac (859796897123) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859796897123 : Int) * 549755813888 = (859796897123 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G004082P08AtanValue.lo = q11EdgeS000G004082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P08.a.hi = N3.frac (214949224281) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214949224281 : Int) * 137438953472 = (214949224281 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G004082P08AtanValue.hi = q11EdgeS000G004082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P08_exact : edge (q11EdgeS000G004082X - pinnedEdge 8) q11EdgeS000G004082Y = q11EdgeS000G004082P08 := by
  rw [q11EdgeS000G004082P08U_exact]
  exact q11EdgeS000G004082P08AtU_exact

end Li2Lean.P0.Q11Data
end
