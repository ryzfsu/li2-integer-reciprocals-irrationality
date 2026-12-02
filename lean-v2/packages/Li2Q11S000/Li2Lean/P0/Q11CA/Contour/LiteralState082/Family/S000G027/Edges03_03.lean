/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082P03U : Rat := ((139144923816472410711 : Rat) / 78159766748616601250)
def q11EdgeS000G027082P03LogArgument : Rat := ((19375553597830998498446778583231867525521 : Rat) / 6108949138198153315257430667101501562500)
def q11EdgeS000G027082P03AtanArgument : Rat := ((46381641272157470237 : Rat) / 1258030821875000000)
theorem q11EdgeS000G027082P03U_exact : q11EdgeS000G027082X - pinnedEdge 3 = q11EdgeS000G027082P03U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (20 : Int) * 312639066994466405000) * (78159766748616601250 : Int) = (139144923816472410711 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 3) = N3.frac (139144923816472410711) (78159766748616601250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P03U = N3.frac (139144923816472410711) (78159766748616601250) := rfl
  have hInt9 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139144923816472410711 : Int) * 78159766748616601250 = (139144923816472410711 : Int) * 78159766748616601250 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 3) = q11EdgeS000G027082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P03LogArgument_exact : q11EdgeS000G027082P03U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P03LogArgument := by
  have hBridge1 : q11EdgeS000G027082P03U = N3.frac (139144923816472410711) (78159766748616601250) := rfl
  have hInt2 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139144923816472410711 : Int) * (139144923816472410711 : Int) * (6108949138198153315257430667101501562500 : Int) = (19361309823891911106640137958231867525521 : Int) * 78159766748616601250 * 78159766748616601250 := rfl
  have hBridge6 : (q11EdgeS000G027082P03U * q11EdgeS000G027082P03U) = N3.frac (19361309823891911106640137958231867525521) (6108949138198153315257430667101501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03U ^ 2) = (q11EdgeS000G027082P03U * q11EdgeS000G027082P03U) := pow_two q11EdgeS000G027082P03U
  have hBridge8 : (q11EdgeS000G027082P03U ^ 2) = N3.frac (19361309823891911106640137958231867525521) (6108949138198153315257430667101501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19361309823891911106640137958231867525521 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 6108949138198153315257430667101501562500) * (6108949138198153315257430667101501562500 : Int) = (19375553597830998498446778583231867525521 : Int) * 6108949138198153315257430667101501562500 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P03U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (19375553597830998498446778583231867525521) (6108949138198153315257430667101501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P03LogArgument = N3.frac (19375553597830998498446778583231867525521) (6108949138198153315257430667101501562500) := rfl
  have hInt23 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19375553597830998498446778583231867525521 : Int) * 6108949138198153315257430667101501562500 = (19375553597830998498446778583231867525521 : Int) * 6108949138198153315257430667101501562500 := rfl
  have hBridge26 : ((q11EdgeS000G027082P03U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P03AtanArgument_exact : q11EdgeS000G027082P03U / q11EdgeS000G027082Y = q11EdgeS000G027082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P03U = N3.frac (139144923816472410711) (78159766748616601250) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1258030821875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139144923816472410711 : Int) * 62527813398893281 * (1258030821875000000 : Int) = (46381641272157470237 : Int) * 78159766748616601250 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P03U / q11EdgeS000G027082Y) = N3.frac (46381641272157470237) (1258030821875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P03AtanArgument = N3.frac (46381641272157470237) (1258030821875000000) := rfl
  have hInt10 : (1258030821875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1258030821875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46381641272157470237 : Int) * 1258030821875000000 = (46381641272157470237 : Int) * 1258030821875000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P03U / q11EdgeS000G027082Y) = q11EdgeS000G027082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P03LogK : Int := 2
def q11EdgeS000G027082P03LogDown : Rat := ((871821240997 : Rat) / 1099511627776)
def q11EdgeS000G027082P03LogUp : Rat := ((435910620499 : Rat) / 549755813888)
def q11EdgeS000G027082P03LogY : Rat := ((-227690386779 : Rat) / 1971332868773)
theorem q11EdgeS000G027082P03LogK_exact : logRed q11EdgeS000G027082P03LogArgument = q11EdgeS000G027082P03LogK := by
  have hBridge1 : q11EdgeS000G027082P03LogArgument = N3.frac (19375553597830998498446778583231867525521) (6108949138198153315257430667101501562500) := rfl
  have hInt2 : (6108949138198153315257430667101501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (682803924935362790376116137777977284381 : Int) * 19375553597830998498446778583231867525521 + (-2165626811601941579235564994671888607547 : Int) * 6108949138198153315257430667101501562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P03LogArgument.num = (19375553597830998498446778583231867525521 : Int) ∧ q11EdgeS000G027082P03LogArgument.den = (6108949138198153315257430667101501562500 : Nat) := N3.canonical hInt2 (682803924935362790376116137777977284381) (-2165626811601941579235564994671888607547) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19375553597830998498446778583231867525521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19375553597830998498446778583231867525521 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19375553597830998498446778583231867525521 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6108949138198153315257430667101501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6108949138198153315257430667101501562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6108949138198153315257430667101501562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12217898276396306630514861334203003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19375553597830998498446778583231867525521 : Int) * 1 * (12217898276396306630514861334203003125000 : Int) = (19375553597830998498446778583231867525521 : Int) * 6108949138198153315257430667101501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P03LogArgument / pow2z (1 : Int)) = N3.frac (19375553597830998498446778583231867525521) (12217898276396306630514861334203003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12217898276396306630514861334203003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217898276396306630514861334203003124999 rfl
  have hInt41 : (4 : Int) * 12217898276396306630514861334203003125000 < (19375553597830998498446778583231867525521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9255067687907768973280890412883590076562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G027082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19375553597830998498446778583231867525521 : Int) - (Nat.log2 6108949138198153315257430667101501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G027082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G027082P03LogDown_exact : rdn (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK) = q11EdgeS000G027082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogArgument = N3.frac (19375553597830998498446778583231867525521) (6108949138198153315257430667101501562500) := rfl
  have hInt10 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19375553597830998498446778583231867525521 : Int) * 1 * (24435796552792613261029722668406006250000 : Int) = (19375553597830998498446778583231867525521 : Int) * 6108949138198153315257430667101501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK) = N3.frac (19375553597830998498446778583231867525521) (24435796552792613261029722668406006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24435796552792613261029722668406006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871821240997 : Int) * 24435796552792613261029722668406006250000 ≤ (19375553597830998498446778583231867525521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6423702773017412880259069098449701221296 rfl
  have hInt18 : (19375553597830998498446778583231867525521 : Int) * 1099511627776 < ((871821240997 : Int)+1) * 24435796552792613261029722668406006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18012093779775200380770653569956305028703 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK)) = N3.frac (871821240997) 1099511627776 := root129_rdn_cert (871821240997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P03LogDown = N3.frac (871821240997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871821240997 : Int) * 1099511627776 = (871821240997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK)) = q11EdgeS000G027082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P03LogUp_exact : rup (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK) = q11EdgeS000G027082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogArgument = N3.frac (19375553597830998498446778583231867525521) (6108949138198153315257430667101501562500) := rfl
  have hInt10 : (6108949138198153315257430667101501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19375553597830998498446778583231867525521 : Int) * 1 * (24435796552792613261029722668406006250000 : Int) = (19375553597830998498446778583231867525521 : Int) * 6108949138198153315257430667101501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK) = N3.frac (19375553597830998498446778583231867525521) (24435796552792613261029722668406006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24435796552792613261029722668406006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871821240998 : Int)-1) * 24435796552792613261029722668406006250000 < (19375553597830998498446778583231867525521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6423702773017412880259069098449701221295 rfl
  have hInt18 : (19375553597830998498446778583231867525521 : Int) * 1099511627776 ≤ (871821240998 : Int) * 24435796552792613261029722668406006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18012093779775200380770653569956305028704 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK)) = N3.frac (871821240998) 1099511627776 := root129_rup_cert (871821240998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P03LogUp = N3.frac (435910620499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871821240998 : Int) * 549755813888 = (435910620499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P03LogArgument / pow2z q11EdgeS000G027082P03LogK)) = q11EdgeS000G027082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P03LogY_exact : logCoordinate q11EdgeS000G027082P03LogDown = q11EdgeS000G027082P03LogY := by
  have hBridge1 : q11EdgeS000G027082P03LogDown = N3.frac (871821240997) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871821240997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227690386779 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P03LogDown - (1 : Rat)) = N3.frac (-227690386779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871821240997 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971332868773 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P03LogDown + (1 : Rat)) = N3.frac (1971332868773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227690386779 : Int) * 1099511627776 * (1971332868773 : Int) = (-227690386779 : Int) * 1099511627776 * (1971332868773 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P03LogDown - (1 : Rat)) / (q11EdgeS000G027082P03LogDown + (1 : Rat))) = N3.frac (-227690386779) (1971332868773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P03LogDown = ((q11EdgeS000G027082P03LogDown - (1 : Rat)) / (q11EdgeS000G027082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P03LogDown = N3.frac (-227690386779) (1971332868773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt23 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227690386779 : Int) * 1971332868773 = (-227690386779 : Int) * 1971332868773 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P03LogDown = q11EdgeS000G027082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P03LogH0 : Rat := ((342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028 : Rat) / 341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865)
def q11EdgeS000G027082P03LogH1 : Rat := ((88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129 : Rat) / 263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555)
def q11EdgeS000G027082P03LogH2 : Rat := ((4562598391815034062199784523727076517908754880926557474742550795335272460128 : Rat) / 22595424678545831683371545272109837322818856327564113030817607766118945192265)
def q11EdgeS000G027082P03LogH3 : Rat := ((167866557771688877762854469002344751746207305588935 : Rat) / 1162868423009046883273268635419329871280937624197757)
def q11EdgeS000G027082P03LogH4 : Rat := ((43214272284636781985734388 : Rat) / 384729174670973817814027371)
def q11EdgeS000G027082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P03LogP1 : Rat := ((51842912231570617994841 : Rat) / 3886153279504786038525529)
def q11EdgeS000G027082P03LogP2 : Rat := ((2687687548650334394609267952496578363502615281 : Rat) / 15102187311805803678873618641809478847804384729841)
def q11EdgeS000G027082P03LogP3 : Rat := ((139337549690564471408298774448537265545608176937537689460103665765321 : Rat) / 58689414749469692684081935771713863176152873578088605274850929262646610889)
def q11EdgeS000G027082P03LogP4 : Rat := ((7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961 : Rat) / 228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281)
def q11EdgeS000G027082P03LogP5 : Rat := ((374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201 : Rat) / 886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649)
def q11EdgeS000G027082P03LogP6 : Rat := ((19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041 : Rat) / 3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321)
theorem q11EdgeS000G027082P03LogH6_exact : hsum (q11EdgeS000G027082P03LogY ^ 2) 6 0 = q11EdgeS000G027082P03LogH6 := by
  have hBridge1 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt2 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge6 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge8 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P03LogH5_exact : hsum (q11EdgeS000G027082P03LogY ^ 2) 5 1 = q11EdgeS000G027082P03LogH5 := by
  have hBridge1 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt2 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge6 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge8 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51842912231570617994841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3886153279504786038525529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH6)) = q11EdgeS000G027082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 5 0 q11EdgeS000G027082P03LogH6 q11EdgeS000G027082P03LogH5 q11EdgeS000G027082P03LogH6_exact hBridge32
theorem q11EdgeS000G027082P03LogH4_exact : hsum (q11EdgeS000G027082P03LogY ^ 2) 4 2 = q11EdgeS000G027082P03LogH4 := by
  have hBridge1 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt2 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge6 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge8 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogH4 = N3.frac (43214272284636781985734388) (384729174670973817814027371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42747686074552646423780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51842912231570617994841 : Int) * (1 : Int) * (42747686074552646423780819 : Int) = (51842912231570617994841 : Int) * 3886153279504786038525529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH5) = N3.frac (51842912231570617994841) (42747686074552646423780819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42747686074552646423780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384729174670973817814027371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42747686074552646423780819 + (51842912231570617994841 : Int) * 9) * (384729174670973817814027371 : Int) = (43214272284636781985734388 : Int) * 9 * 42747686074552646423780819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH5)) = N3.frac (43214272284636781985734388) (384729174670973817814027371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384729174670973817814027371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384729174670973817814027371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43214272284636781985734388 : Int) * 384729174670973817814027371 = (43214272284636781985734388 : Int) * 384729174670973817814027371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH5)) = q11EdgeS000G027082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 4 1 q11EdgeS000G027082P03LogH5 q11EdgeS000G027082P03LogH4 q11EdgeS000G027082P03LogH5_exact hBridge32
theorem q11EdgeS000G027082P03LogH3_exact : hsum (q11EdgeS000G027082P03LogY ^ 2) 3 3 = q11EdgeS000G027082P03LogH3 := by
  have hBridge1 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt2 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge6 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge8 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogH3 = N3.frac (167866557771688877762854469002344751746207305588935) (1162868423009046883273268635419329871280937624197757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P03LogH4 = N3.frac (43214272284636781985734388) (384729174670973817814027371) := rfl
  have hInt19 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384729174670973817814027371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166124060429863840467609805059904267325848232028251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51842912231570617994841 : Int) * (43214272284636781985734388 : Int) * (166124060429863840467609805059904267325848232028251 : Int) = (248928191689291042177809134634354917194153365812 : Int) * 3886153279504786038525529 * 384729174670973817814027371 := rfl
  have hBridge23 : ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH4) = N3.frac (248928191689291042177809134634354917194153365812) (166124060429863840467609805059904267325848232028251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166124060429863840467609805059904267325848232028251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1162868423009046883273268635419329871280937624197757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166124060429863840467609805059904267325848232028251 + (248928191689291042177809134634354917194153365812 : Int) * 7) * (1162868423009046883273268635419329871280937624197757 : Int) = (167866557771688877762854469002344751746207305588935 : Int) * 7 * 166124060429863840467609805059904267325848232028251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH4)) = N3.frac (167866557771688877762854469002344751746207305588935) (1162868423009046883273268635419329871280937624197757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1162868423009046883273268635419329871280937624197757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1162868423009046883273268635419329871280937624197757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167866557771688877762854469002344751746207305588935 : Int) * 1162868423009046883273268635419329871280937624197757 = (167866557771688877762854469002344751746207305588935 : Int) * 1162868423009046883273268635419329871280937624197757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH4)) = q11EdgeS000G027082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 3 2 q11EdgeS000G027082P03LogH4 q11EdgeS000G027082P03LogH3 q11EdgeS000G027082P03LogH4_exact hBridge32
theorem q11EdgeS000G027082P03LogH2_exact : hsum (q11EdgeS000G027082P03LogY ^ 2) 2 4 = q11EdgeS000G027082P03LogH2 := by
  have hBridge1 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt2 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge6 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge8 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogH2 = N3.frac (4562598391815034062199784523727076517908754880926557474742550795335272460128) (22595424678545831683371545272109837322818856327564113030817607766118945192265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P03LogH3 = N3.frac (167866557771688877762854469002344751746207305588935) (1162868423009046883273268635419329871280937624197757) := rfl
  have hInt19 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1162868423009046883273268635419329871280937624197757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4519084935709166336674309054421967464563771265512822606163521553223789038453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51842912231570617994841 : Int) * (167866557771688877762854469002344751746207305588935 : Int) * (4519084935709166336674309054421967464563771265512822606163521553223789038453 : Int) = (8702691221173545105095093861021810668996723082746973715805848422296684335 : Int) * 3886153279504786038525529 * 1162868423009046883273268635419329871280937624197757 := rfl
  have hBridge23 : ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH3) = N3.frac (8702691221173545105095093861021810668996723082746973715805848422296684335) (4519084935709166336674309054421967464563771265512822606163521553223789038453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4519084935709166336674309054421967464563771265512822606163521553223789038453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22595424678545831683371545272109837322818856327564113030817607766118945192265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4519084935709166336674309054421967464563771265512822606163521553223789038453 + (8702691221173545105095093861021810668996723082746973715805848422296684335 : Int) * 5) * (22595424678545831683371545272109837322818856327564113030817607766118945192265 : Int) = (4562598391815034062199784523727076517908754880926557474742550795335272460128 : Int) * 5 * 4519084935709166336674309054421967464563771265512822606163521553223789038453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH3)) = N3.frac (4562598391815034062199784523727076517908754880926557474742550795335272460128) (22595424678545831683371545272109837322818856327564113030817607766118945192265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22595424678545831683371545272109837322818856327564113030817607766118945192265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22595424678545831683371545272109837322818856327564113030817607766118945192265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4562598391815034062199784523727076517908754880926557474742550795335272460128 : Int) * 22595424678545831683371545272109837322818856327564113030817607766118945192265 = (4562598391815034062199784523727076517908754880926557474742550795335272460128 : Int) * 22595424678545831683371545272109837322818856327564113030817607766118945192265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH3)) = q11EdgeS000G027082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 2 3 q11EdgeS000G027082P03LogH3 q11EdgeS000G027082P03LogH2 q11EdgeS000G027082P03LogH3_exact hBridge32
theorem q11EdgeS000G027082P03LogH1_exact : hsum (q11EdgeS000G027082P03LogY ^ 2) 1 5 = q11EdgeS000G027082P03LogH1 := by
  have hBridge1 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt2 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge6 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge8 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogH1 = N3.frac (88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129) (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P03LogH2 = N3.frac (4562598391815034062199784523727076517908754880926557474742550795335272460128) (22595424678545831683371545272109837322818856327564113030817607766118945192265) := rfl
  have hInt19 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22595424678545831683371545272109837322818856327564113030817607766118945192265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87809283716334259660401545347262096758805601538710044113144464026018036844811674758998320744015833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51842912231570617994841 : Int) * (4562598391815034062199784523727076517908754880926557474742550795335272460128 : Int) * (87809283716334259660401545347262096758805601538710044113144464026018036844811674758998320744015833185 : Int) = (236538387974772060418501089853825520834636087548956445256808344146048309206423153973086648482199648 : Int) * 3886153279504786038525529 * 22595424678545831683371545272109837322818856327564113030817607766118945192265 := rfl
  have hBridge23 : ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH2) = N3.frac (236538387974772060418501089853825520834636087548956445256808344146048309206423153973086648482199648) (87809283716334259660401545347262096758805601538710044113144464026018036844811674758998320744015833185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87809283716334259660401545347262096758805601538710044113144464026018036844811674758998320744015833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87809283716334259660401545347262096758805601538710044113144464026018036844811674758998320744015833185 + (236538387974772060418501089853825520834636087548956445256808344146048309206423153973086648482199648 : Int) * 3) * (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 : Int) = (88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129 : Int) * 3 * 87809283716334259660401545347262096758805601538710044113144464026018036844811674758998320744015833185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH2)) = N3.frac (88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129) (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129 : Int) * 263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 = (88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129 : Int) * 263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH2)) = q11EdgeS000G027082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 1 4 q11EdgeS000G027082P03LogH2 q11EdgeS000G027082P03LogH1 q11EdgeS000G027082P03LogH2_exact hBridge32
theorem q11EdgeS000G027082P03LogH0_exact : hsum (q11EdgeS000G027082P03LogY ^ 2) 0 6 = q11EdgeS000G027082P03LogH0 := by
  have hBridge1 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt2 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge6 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge8 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P03LogH0 = N3.frac (342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028) (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P03LogH1 = N3.frac (88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129) (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555) := rfl
  have hInt19 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51842912231570617994841 : Int) * (88518898880258575841657048616823573321309509801356913448914889058456181772430944220917580689462432129 : Int) * (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) = (1529692501828173334176223237916948376902989332854882294578784337939946219889775231210510789578047214085895781706216344882163 : Int) * 3886153279504786038525529 * 263427851149002778981204636041786290276416804616130132339433392078054110534435024276994962232047499555 := rfl
  have hBridge23 : ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH1) = N3.frac (1529692501828173334176223237916948376902989332854882294578784337939946219889775231210510789578047214085895781706216344882163) (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 + (1529692501828173334176223237916948376902989332854882294578784337939946219889775231210510789578047214085895781706216344882163 : Int) * 1) * (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) = (342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028 : Int) * 1 * 341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH1)) = N3.frac (342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028) (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028 : Int) * 341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 = (342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028 : Int) * 341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P03LogY ^ 2) * q11EdgeS000G027082P03LogH1)) = q11EdgeS000G027082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 0 5 q11EdgeS000G027082P03LogH1 q11EdgeS000G027082P03LogH0 q11EdgeS000G027082P03LogH1_exact hBridge32
theorem q11EdgeS000G027082P03LogP0_exact : (q11EdgeS000G027082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P03LogP0 := by
  have hBridge1 : q11EdgeS000G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P03LogP1_exact : (q11EdgeS000G027082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P03LogP1 := by
  have hBridge1 : q11EdgeS000G027082P03LogP1 = N3.frac (51842912231570617994841) (3886153279504786038525529) := rfl
  have hBridge2 : q11EdgeS000G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt4 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge8 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge10 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51842912231570617994841 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1 * 3886153279504786038525529 := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogP0 * (q11EdgeS000G027082P03LogY ^ 2)) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51842912231570617994841 : Int) * 3886153279504786038525529 = (51842912231570617994841 : Int) * 3886153279504786038525529 := rfl
  have hBridge19 : (q11EdgeS000G027082P03LogP0 * (q11EdgeS000G027082P03LogY ^ 2)) = q11EdgeS000G027082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 0 q11EdgeS000G027082P03LogP0 q11EdgeS000G027082P03LogP1 q11EdgeS000G027082P03LogP0_exact hBridge19
theorem q11EdgeS000G027082P03LogP2_exact : (q11EdgeS000G027082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P03LogP2 := by
  have hBridge1 : q11EdgeS000G027082P03LogP2 = N3.frac (2687687548650334394609267952496578363502615281) (15102187311805803678873618641809478847804384729841) := rfl
  have hBridge2 : q11EdgeS000G027082P03LogP1 = N3.frac (51842912231570617994841) (3886153279504786038525529) := rfl
  have hBridge3 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt4 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge8 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge10 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge9.trans hBridge8
  have hInt11 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15102187311805803678873618641809478847804384729841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51842912231570617994841 : Int) * (51842912231570617994841 : Int) * (15102187311805803678873618641809478847804384729841 : Int) = (2687687548650334394609267952496578363502615281 : Int) * 3886153279504786038525529 * 3886153279504786038525529 := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogP1 * (q11EdgeS000G027082P03LogY ^ 2)) = N3.frac (2687687548650334394609267952496578363502615281) (15102187311805803678873618641809478847804384729841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15102187311805803678873618641809478847804384729841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15102187311805803678873618641809478847804384729841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2687687548650334394609267952496578363502615281 : Int) * 15102187311805803678873618641809478847804384729841 = (2687687548650334394609267952496578363502615281 : Int) * 15102187311805803678873618641809478847804384729841 := rfl
  have hBridge19 : (q11EdgeS000G027082P03LogP1 * (q11EdgeS000G027082P03LogY ^ 2)) = q11EdgeS000G027082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 1 q11EdgeS000G027082P03LogP1 q11EdgeS000G027082P03LogP2 q11EdgeS000G027082P03LogP1_exact hBridge19
theorem q11EdgeS000G027082P03LogP3_exact : (q11EdgeS000G027082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P03LogP3 := by
  have hBridge1 : q11EdgeS000G027082P03LogP3 = N3.frac (139337549690564471408298774448537265545608176937537689460103665765321) (58689414749469692684081935771713863176152873578088605274850929262646610889) := rfl
  have hBridge2 : q11EdgeS000G027082P03LogP2 = N3.frac (2687687548650334394609267952496578363502615281) (15102187311805803678873618641809478847804384729841) := rfl
  have hBridge3 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt4 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge8 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge10 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge9.trans hBridge8
  have hInt11 : (15102187311805803678873618641809478847804384729841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58689414749469692684081935771713863176152873578088605274850929262646610889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2687687548650334394609267952496578363502615281 : Int) * (51842912231570617994841 : Int) * (58689414749469692684081935771713863176152873578088605274850929262646610889 : Int) = (139337549690564471408298774448537265545608176937537689460103665765321 : Int) * 15102187311805803678873618641809478847804384729841 * 3886153279504786038525529 := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogP2 * (q11EdgeS000G027082P03LogY ^ 2)) = N3.frac (139337549690564471408298774448537265545608176937537689460103665765321) (58689414749469692684081935771713863176152873578088605274850929262646610889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58689414749469692684081935771713863176152873578088605274850929262646610889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58689414749469692684081935771713863176152873578088605274850929262646610889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139337549690564471408298774448537265545608176937537689460103665765321 : Int) * 58689414749469692684081935771713863176152873578088605274850929262646610889 = (139337549690564471408298774448537265545608176937537689460103665765321 : Int) * 58689414749469692684081935771713863176152873578088605274850929262646610889 := rfl
  have hBridge19 : (q11EdgeS000G027082P03LogP2 * (q11EdgeS000G027082P03LogY ^ 2)) = q11EdgeS000G027082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 2 q11EdgeS000G027082P03LogP2 q11EdgeS000G027082P03LogP3 q11EdgeS000G027082P03LogP2_exact hBridge19
theorem q11EdgeS000G027082P03LogP4_exact : (q11EdgeS000G027082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P03LogP4 := by
  have hBridge1 : q11EdgeS000G027082P03LogP4 = N3.frac (7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961) (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281) := rfl
  have hBridge2 : q11EdgeS000G027082P03LogP3 = N3.frac (139337549690564471408298774448537265545608176937537689460103665765321) (58689414749469692684081935771713863176152873578088605274850929262646610889) := rfl
  have hBridge3 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt4 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge8 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge10 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge9.trans hBridge8
  have hInt11 : (58689414749469692684081935771713863176152873578088605274850929262646610889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139337549690564471408298774448537265545608176937537689460103665765321 : Int) * (51842912231570617994841 : Int) * (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 : Int) = (7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961 : Int) * 58689414749469692684081935771713863176152873578088605274850929262646610889 * 3886153279504786038525529 := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogP3 * (q11EdgeS000G027082P03LogY ^ 2)) = N3.frac (7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961) (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961 : Int) * 228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 = (7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961 : Int) * 228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 := rfl
  have hBridge19 : (q11EdgeS000G027082P03LogP3 * (q11EdgeS000G027082P03LogY ^ 2)) = q11EdgeS000G027082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 3 q11EdgeS000G027082P03LogP3 q11EdgeS000G027082P03LogP4 q11EdgeS000G027082P03LogP3_exact hBridge19
theorem q11EdgeS000G027082P03LogP5_exact : (q11EdgeS000G027082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P03LogP5 := by
  have hBridge1 : q11EdgeS000G027082P03LogP5 = N3.frac (374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201) (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649) := rfl
  have hBridge2 : q11EdgeS000G027082P03LogP4 = N3.frac (7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961) (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281) := rfl
  have hBridge3 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt4 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge8 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge10 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge9.trans hBridge8
  have hInt11 : (228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7223664359170043613277830427452821406096567104499784897692639416896484540168152126694708961 : Int) * (51842912231570617994841 : Int) * (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 : Int) = (374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201 : Int) * 228076061600868206910133884018862588983910653347298815878297309158488407389121233140255378555885281 * 3886153279504786038525529 := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogP4 * (q11EdgeS000G027082P03LogY ^ 2)) = N3.frac (374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201) (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201 : Int) * 886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 = (374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201 : Int) * 886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 := rfl
  have hBridge19 : (q11EdgeS000G027082P03LogP4 * (q11EdgeS000G027082P03LogY ^ 2)) = q11EdgeS000G027082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 4 q11EdgeS000G027082P03LogP4 q11EdgeS000G027082P03LogP5 q11EdgeS000G027082P03LogP4_exact hBridge19
theorem q11EdgeS000G027082P03LogP6_exact : (q11EdgeS000G027082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P03LogP6 := by
  have hBridge1 : q11EdgeS000G027082P03LogP6 = N3.frac (19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041) (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321) := rfl
  have hBridge2 : q11EdgeS000G027082P03LogP5 = N3.frac (374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201) (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649) := rfl
  have hBridge3 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hInt4 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge8 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge10 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge9.trans hBridge8
  have hInt11 : (886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (374495797362777383919638676586100947091534283578859058903442088271532654659980216149262495684714986607289894470201 : Int) * (51842912231570617994841 : Int) * (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 : Int) = (19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041 : Int) * 886338534766749583148674035812281921302962577242797161093562341935386243344601492916162592097681172886367160415602513838649 * 3886153279504786038525529 := rfl
  have hBridge15 : (q11EdgeS000G027082P03LogP5 * (q11EdgeS000G027082P03LogY ^ 2)) = N3.frac (19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041) (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041 : Int) * 3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 = (19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041 : Int) * 3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 := rfl
  have hBridge19 : (q11EdgeS000G027082P03LogP5 * (q11EdgeS000G027082P03LogY ^ 2)) = q11EdgeS000G027082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03LogY ^ 2) 5 q11EdgeS000G027082P03LogP5 q11EdgeS000G027082P03LogP6 q11EdgeS000G027082P03LogP5_exact hBridge19
def q11EdgeS000G027082P03LogPositive : QI := ⟨((1269119410431 : Rat) / 1099511627776), ((317279852609 : Rat) / 274877906944)⟩
theorem q11EdgeS000G027082P03LogPositive_exact : logPos q11EdgeS000G027082P03LogArgument q11EdgeS000G027082P03LogK = q11EdgeS000G027082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P03LogArgument q11EdgeS000G027082P03LogK q11EdgeS000G027082P03LogDown q11EdgeS000G027082P03LogUp q11EdgeS000G027082P03LogY q11EdgeS000G027082P03LogH0 q11EdgeS000G027082P03LogP6 q11EdgeS000G027082P03LogPositive
    q11EdgeS000G027082P03LogDown_exact q11EdgeS000G027082P03LogUp_exact q11EdgeS000G027082P03LogY_exact q11EdgeS000G027082P03LogH0_exact q11EdgeS000G027082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P03LogDown = N3.frac (871821240997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P03LogUp = N3.frac (435910620499) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082P03LogY = N3.frac (-227690386779) (1971332868773) := rfl
  have hBridge7 : q11EdgeS000G027082P03LogH0 = N3.frac (342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028) (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865) := rfl
  have hBridge8 : q11EdgeS000G027082P03LogP6 = N3.frac (19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041) (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871821240997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871821240996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971332868773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971332868772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227690386779 : Int) * 1 < (0 : Int) * 1971332868773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227690386778 rfl
  have hBridge16 : q11EdgeS000G027082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082P03LogY) = N3.frac (227690386779) (1971332868773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227690386779) (1971332868773))
  have hInt18 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227690386779 : Int) * (342770028387026762846415727025645488078543581571331789315600285983063649907561350003933108747185298775337252541713184172762028 : Int) * (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 : Int) = (-78045440339690933138324703860297704432739821618984471687407168814046774690828091379066922701890488805739214057389875735579847312044427812 : Int) * 1971332868773 * 341240335885198589512239503787728539701640592238476907021021501645123703687671574772722597957607251561251356760006967827879865 := rfl
  have hBridge22 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0) = N3.frac (-78045440339690933138324703860297704432739821618984471687407168814046774690828091379066922701890488805739214057389875735579847312044427812) (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78045440339690933138324703860297704432739821618984471687407168814046774690828091379066922701890488805739214057389875735579847312044427812 : Int) * (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 : Int) = (-156090880679381866276649407720595408865479643237968943374814337628093549381656182758133845403780977611478428114779751471159694624088855624 : Int) * 1 * 672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) = N3.frac (-156090880679381866276649407720595408865479643237968943374814337628093549381656182758133845403780977611478428114779751471159694624088855624) (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6790152381546029678661991984626202399079648591073734427903375142906654858143753326796521864969778406117968378846111458613503065241707195753875593867241825886133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227690386779 : Int) * (19414952753770523221905148154149113973287178404426037081632383315542452344030255180966555984750517230580645944782316617024219588646233041 : Int) * (6790152381546029678661991984626202399079648591073734427903375142906654858143753326796521864969778406117968378846111458613503065241707195753875593867241825886133 : Int) = (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939 : Int) * 1971332868773 * 3444447403635270710482532128827268690117619392126329949564723684145017486869018616417027382754223037308458233958017304140010762069573973477773370321 := rfl
  have hBridge32 : ((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) = N3.frac (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939) (6790152381546029678661991984626202399079648591073734427903375142906654858143753326796521864969778406117968378846111458613503065241707195753875593867241825886133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971332868773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227690386779 : Int) * (-227690386779 : Int) * (3886153279504786038525529 : Int) = (51842912231570617994841 : Int) * 1971332868773 * 1971332868773 := rfl
  have hBridge37 : (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) = N3.frac (51842912231570617994841) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082P03LogY ^ 2) = (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogY) := pow_two q11EdgeS000G027082P03LogY
  have hBridge39 : (q11EdgeS000G027082P03LogY ^ 2) = N3.frac (51842912231570617994841) (3886153279504786038525529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3886153279504786038525529 - (51842912231570617994841 : Int) * 1) * (3886153279504786038525529 : Int) = (3834310367273215420530688 : Int) * 1 * 3886153279504786038525529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2)) = N3.frac (3834310367273215420530688) (3886153279504786038525529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6790152381546029678661991984626202399079648591073734427903375142906654858143753326796521864969778406117968378846111458613503065241707195753875593867241825886133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3886153279504786038525529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6699568905126813598215544245808688129603068584058871320985948659525509597655213401093730952958312447406060747026428332114865964458083360844122948825002882891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3834310367273215420530688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939 : Int) * 3886153279504786038525529 * (6699568905126813598215544245808688129603068584058871320985948659525509597655213401093730952958312447406060747026428332114865964458083360844122948825002882891776 : Int) = (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939 : Int) * 6790152381546029678661991984626202399079648591073734427903375142906654858143753326796521864969778406117968378846111458613503065241707195753875593867241825886133 * (3834310367273215420530688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))) = N3.frac (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939) (6699568905126813598215544245808688129603068584058871320985948659525509597655213401093730952958312447406060747026428332114865964458083360844122948825002882891776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6699568905126813598215544245808688129603068584058871320985948659525509597655213401093730952958312447406060747026428332114865964458083360844122948825002882891776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939 : Int) * (3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 : Int) = (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939 : Int) * 1 * 6699568905126813598215544245808688129603068584058871320985948659525509597655213401093730952958312447406060747026428332114865964458083360844122948825002882891776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2)))) = N3.frac (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939) (3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G027082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G027082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G027082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435910620499 : Int) * 1099511627776 - (871821240997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G027082P03LogUp - q11EdgeS000G027082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871821240997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871821240997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871821240997 : Int) = (1 : Int) * 1099511627776 * (871821240997 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082P03LogUp - q11EdgeS000G027082P03LogDown) / q11EdgeS000G027082P03LogDown) = N3.frac (1) (871821240997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26319734984426767707275352394248417652012055151659851618159084019564501990788338361439657315193370329095238649032397019022687717513898917601911584669654182789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-156090880679381866276649407720595408865479643237968943374814337628093549381656182758133845403780977611478428114779751471159694624088855624 : Int) * 3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 - (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939 : Int) * 672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645) * (26319734984426767707275352394248417652012055151659851618159084019564501990788338361439657315193370329095238649032397019022687717513898917601911584669654182789120 : Int) = (-6107151857440450909801783978444294975603980256241169793275612238267839519684870711834386196604655729190739169117919332837025318431939059682485055361644044942779 : Int) * 672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 * 3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) = N3.frac (-6107151857440450909801783978444294975603980256241169793275612238267839519684870711834386196604655729190739169117919332837025318431939059682485055361644044942779) (26319734984426767707275352394248417652012055151659851618159084019564501990788338361439657315193370329095238649032397019022687717513898917601911584669654182789120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26319734984426767707275352394248417652012055151659851618159084019564501990788338361439657315193370329095238649032397019022687717513898917601911584669654182789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2510045526926686068275008429932443394852834239164338266197117235142183493689378582138028842467629464063190331366767599012631198645963565597716482607808512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6107151857440450909801783978444294975603980256241169793275612238267839519684870711834386196604655729190739169117919332837025318431939059682485055361644044942779 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 26319734984426767707275352394248417652012055151659851618159084019564501990788338361439657315193370329095238649032397019022687717513898917601911584669654182789120) * (2510045526926686068275008429932443394852834239164338266197117235142183493689378582138028842467629464063190331366767599012631198645963565597716482607808512000000000000000000000 : Int) = (2897238572849301270969461465184187375176912158885087666743820998359046184623953343395617431152715231064427620040351215162538968023924527096912473536862139856838201102035918133 : Int) * 26319734984426767707275352394248417652012055151659851618159084019564501990788338361439657315193370329095238649032397019022687717513898917601911584669654182789120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) + ((q11EdgeS000G027082P03LogK : Rat) * L2.lo)) = N3.frac (2897238572849301270969461465184187375176912158885087666743820998359046184623953343395617431152715231064427620040351215162538968023924527096912473536862139856838201102035918133) (2510045526926686068275008429932443394852834239164338266197117235142183493689378582138028842467629464063190331366767599012631198645963565597716482607808512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-156090880679381866276649407720595408865479643237968943374814337628093549381656182758133845403780977611478428114779751471159694624088855624 : Int) * 3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 + (4420598101802021583004784428469509674217911124945340468615073753807447376406423973832343771231402494051211201919143547489883374149489078106659364939 : Int) * 672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645) * (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 : Int) = (-42750063001596890577414265474979538542096215729524218329185298216327218524875275771435996739111032289499719909479802097648071438799686246620951588939775784456163 : Int) * 672698290281630633851976331797720901803401174192063398869862302254998049777080404689357814499495413859069520247443022363603530760853955645 * 3349784452563406799107772122904344064801534292029435660492974329762754798827606700546865476479156223703030373513214166057432982229041680422061474412501441445888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) = N3.frac (-42750063001596890577414265474979538542096215729524218329185298216327218524875275771435996739111032289499719909479802097648071438799686246620951588939775784456163) (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871821240997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42750063001596890577414265474979538542096215729524218329185298216327218524875275771435996739111032289499719909479802097648071438799686246620951588939775784456163 : Int) * 871821240997 + (1 : Int) * 184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840) * (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 : Int) = (-42750063001385564979657211800780060500493490707493133678051279545083906108092026679681110124911938394001306750273278578200067590850880849751246611639477940457443 : Int) * 184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 * 871821240997 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) + ((q11EdgeS000G027082P03LogUp - q11EdgeS000G027082P03LogDown) / q11EdgeS000G027082P03LogDown)) = N3.frac (-42750063001385564979657211800780060500493490707493133678051279545083906108092026679681110124911938394001306750273278578200067590850880849751246611639477940457443) (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17570318688486802477925059009527103763969839674150367863379820645995284455825650074966201897273406248442332319567373193088418390521744959184015378254659584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42750063001385564979657211800780060500493490707493133678051279545083906108092026679681110124911938394001306750273278578200067590850880849751246611639477940457443 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840) * (17570318688486802477925059009527103763969839674150367863379820645995284455825650074966201897273406248442332319567373193088418390521744959184015378254659584000000000000000000000 : Int) = (20280670010011636395920651827840823302705920705201226300149535579413192109921793990110559685075660255088515335442071537169042133778092772584391877511447698627959719781795902349 : Int) * 184238144890987373950927466759738923564084386061618961327113588136951513935518368530077601206353592303666670543226779133158814022597292423213381092687579279523840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) + ((q11EdgeS000G027082P03LogUp - q11EdgeS000G027082P03LogDown) / q11EdgeS000G027082P03LogDown)) + ((q11EdgeS000G027082P03LogK : Rat) * L2.hi)) = N3.frac (20280670010011636395920651827840823302705920705201226300149535579413192109921793990110559685075660255088515335442071537169042133778092772584391877511447698627959719781795902349) (17570318688486802477925059009527103763969839674150367863379820645995284455825650074966201897273406248442332319567373193088418390521744959184015378254659584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2510045526926686068275008429932443394852834239164338266197117235142183493689378582138028842467629464063190331366767599012631198645963565597716482607808512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269119410431 : Int) * 2510045526926686068275008429932443394852834239164338266197117235142183493689378582138028842467629464063190331366767599012631198645963565597716482607808512000000000000000000000 ≤ (2897238572849301270969461465184187375176912158885087666743820998359046184623953343395617431152715231064427620040351215162538968023924527096912473536862139856838201102035918133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785840458058117403354278101646374171493651277622285600287585381561207827418948854290255115796158567168581700998908601414345030816716955200811186915349426359149414033504862208 rfl
  have hInt115 : (2897238572849301270969461465184187375176912158885087666743820998359046184623953343395617431152715231064427620040351215162538968023924527096912473536862139856838201102035918133 : Int) * 1099511627776 < ((1269119410431 : Int)+1) * 2510045526926686068275008429932443394852834239164338266197117235142183493689378582138028842467629464063190331366767599012631198645963565597716482607808512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1724205068868568664920730328286069223359182961542052665909531853580975666270429727847773726671470896894608630367858997598286167829246610396905295692459085640850585966495137791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) + ((q11EdgeS000G027082P03LogK : Rat) * L2.lo))) = N3.frac (1269119410431) 1099511627776 := root129_rdn_cert (1269119410431 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17570318688486802477925059009527103763969839674150367863379820645995284455825650074966201897273406248442332319567373193088418390521744959184015378254659584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269119410436 : Int)-1) * 17570318688486802477925059009527103763969839674150367863379820645995284455825650074966201897273406248442332319567373193088418390521744959184015378254659584000000000000000000000 < (20280670010011636395920651827840823302705920705201226300149535579413192109921793990110559685075660255088515335442071537169042133778092772584391877511447698627959719781795902349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8367367317613905080590367899706937629394786597789212409449919300742805832875821125137368762942952929360059312175038779510582505954964047157576655014714283043240124355732045823 rfl
  have hInt119 : (20280670010011636395920651827840823302705920705201226300149535579413192109921793990110559685075660255088515335442071537169042133778092772584391877511447698627959719781795902349 : Int) * 1099511627776 ≤ (1269119410436 : Int) * 17570318688486802477925059009527103763969839674150367863379820645995284455825650074966201897273406248442332319567373193088418390521744959184015378254659584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9202951370872897397334691109820166134575053076361155453929901345252478622949828949828833134330453319082273007392334413577835884566780912026438723239945300956759875644267954176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) + ((q11EdgeS000G027082P03LogUp - q11EdgeS000G027082P03LogDown) / q11EdgeS000G027082P03LogDown)) + ((q11EdgeS000G027082P03LogK : Rat) * L2.hi))) = N3.frac (1269119410436) 1099511627776 := root129_rup_cert (1269119410436 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082P03LogPositive.lo = N3.frac (1269119410431) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G027082P03LogPositive.hi = N3.frac (317279852609) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269119410431 : Int) * 1099511627776 = (1269119410431 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) + ((q11EdgeS000G027082P03LogK : Rat) * L2.lo))) = q11EdgeS000G027082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269119410436 : Int) * 274877906944 = (317279852609 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082P03LogY * q11EdgeS000G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P03LogY) * q11EdgeS000G027082P03LogP6) / ((1 : Rat) - (q11EdgeS000G027082P03LogY ^ 2))))) + ((q11EdgeS000G027082P03LogUp - q11EdgeS000G027082P03LogDown) / q11EdgeS000G027082P03LogDown)) + ((q11EdgeS000G027082P03LogK : Rat) * L2.hi))) = q11EdgeS000G027082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082P03LogValue : QI := ⟨((1269119410431 : Rat) / 1099511627776), ((317279852609 : Rat) / 274877906944)⟩
theorem q11EdgeS000G027082P03LogValue_exact : logI q11EdgeS000G027082P03LogArgument = q11EdgeS000G027082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P03LogArgument q11EdgeS000G027082P03LogK q11EdgeS000G027082P03LogPositive q11EdgeS000G027082P03LogValue q11EdgeS000G027082P03LogK_exact q11EdgeS000G027082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P03LogArgument = N3.frac (19375553597830998498446778583231867525521) (6108949138198153315257430667101501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6108949138198153315257430667101501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6108949138198153315257430667101501562499 rfl
  have hInt7 : (0 : Int) * 6108949138198153315257430667101501562500 < (19375553597830998498446778583231867525521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19375553597830998498446778583231867525520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P03LogPositive.lo = N3.frac (1269119410431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082P03LogPositive.hi = N3.frac (317279852609) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G027082P03LogValue.lo = N3.frac (1269119410431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082P03LogValue.hi = N3.frac (317279852609) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269119410431 : Int) * 1099511627776 = (1269119410431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082P03LogPositive.lo = q11EdgeS000G027082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317279852609 : Int) * 274877906944 = (317279852609 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G027082P03LogPositive.hi = q11EdgeS000G027082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P03AtanMagnitude : Rat := ((46381641272157470237 : Rat) / 1258030821875000000)
def q11EdgeS000G027082P03AtanReduced : Rat := ((1258030821875000000 : Rat) / 46381641272157470237)
def q11EdgeS000G027082P03AtanRatio : Rat := ((1258030821875000000 : Rat) / 46381641272157470237)
def q11EdgeS000G027082P03AtanDown : Rat := ((14911282555 : Rat) / 549755813888)
def q11EdgeS000G027082P03AtanUp : Rat := ((29822565111 : Rat) / 1099511627776)
def q11EdgeS000G027082P03AtanIndex : Nat := 0
theorem q11EdgeS000G027082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P03AtanArgument = q11EdgeS000G027082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P03AtanArgument = N3.frac (46381641272157470237) (1258030821875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1258030821875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258030821874999999 rfl
  have hInt5 : (0 : Int) * 1258030821875000000 ≤ (46381641272157470237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46381641272157470237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P03AtanMagnitude = N3.frac (46381641272157470237) (1258030821875000000) := rfl
  have hInt8 : (1258030821875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1258030821875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46381641272157470237 : Int) * 1258030821875000000 = (46381641272157470237 : Int) * 1258030821875000000 := rfl
  have hBridge11 : q11EdgeS000G027082P03AtanArgument = q11EdgeS000G027082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P03AtanMagnitude = q11EdgeS000G027082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P03AtanMagnitude = N3.frac (46381641272157470237) (1258030821875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1258030821875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258030821874999999 rfl
  have hInt5 : (1 : Int) * 1258030821875000000 < (46381641272157470237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45123610450282470236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1258030821875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1258030821875000000 * (46381641272157470237 : Int) = (1258030821875000000 : Int) * 1 * (46381641272157470237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P03AtanMagnitude) = N3.frac (1258030821875000000) (46381641272157470237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P03AtanReduced = N3.frac (1258030821875000000) (46381641272157470237) := rfl
  have hInt14 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1258030821875000000 : Int) * 46381641272157470237 = (1258030821875000000 : Int) * 46381641272157470237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P03AtanMagnitude) = q11EdgeS000G027082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P03AtanIndex_exact : atIdx q11EdgeS000G027082P03AtanReduced = q11EdgeS000G027082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P03AtanReduced = N3.frac (1258030821875000000) (46381641272157470237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46381641272157470237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46381641272157470236 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1258030821875000000 : Int) * 8 < (1 : Int) * 46381641272157470237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36317394697157470236 rfl
  have hBridge13 : q11EdgeS000G027082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P03AtanIndex]
theorem q11EdgeS000G027082P03AtanRatio_exact : (q11EdgeS000G027082P03AtanReduced - (q11EdgeS000G027082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P03AtanReduced * ((q11EdgeS000G027082P03AtanIndex : Rat) / 4)) = q11EdgeS000G027082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P03AtanReduced = N3.frac (1258030821875000000) (46381641272157470237) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1258030821875000000 : Int) * 1 - (0 : Int) * 46381641272157470237) * (46381641272157470237 : Int) = (1258030821875000000 : Int) * 46381641272157470237 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P03AtanReduced - ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1258030821875000000) (46381641272157470237) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1258030821875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46381641272157470237 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P03AtanReduced * ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P03AtanReduced * ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1258030821875000000 : Int) * 1 * (46381641272157470237 : Int) = (1258030821875000000 : Int) * 46381641272157470237 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P03AtanReduced - ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P03AtanReduced * ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1258030821875000000) (46381641272157470237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P03AtanRatio = N3.frac (1258030821875000000) (46381641272157470237) := rfl
  have hInt35 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46381641272157470237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1258030821875000000 : Int) * 46381641272157470237 = (1258030821875000000 : Int) * 46381641272157470237 := rfl
  have hBridge38 : ((q11EdgeS000G027082P03AtanReduced - ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P03AtanReduced * ((q11EdgeS000G027082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P03AtanDown_exact : rdn q11EdgeS000G027082P03AtanRatio = q11EdgeS000G027082P03AtanDown := by
  have hBridge1 : q11EdgeS000G027082P03AtanRatio = N3.frac (1258030821875000000) (46381641272157470237) := rfl
  have hInt2 : 0 < (46381641272157470237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29822565110 : Int) * 46381641272157470237 ≤ (1258030821875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4580972084180368930 rfl
  have hInt4 : (1258030821875000000 : Int) * 1099511627776 < ((29822565110 : Int)+1) * 46381641272157470237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41800669187977101306 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P03AtanRatio) = N3.frac (29822565110) 1099511627776 := root129_rdn_cert (29822565110 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29822565110 : Int) * 549755813888 = (14911282555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P03AtanRatio) = q11EdgeS000G027082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P03AtanUp_exact : rup q11EdgeS000G027082P03AtanRatio = q11EdgeS000G027082P03AtanUp := by
  have hBridge1 : q11EdgeS000G027082P03AtanRatio = N3.frac (1258030821875000000) (46381641272157470237) := rfl
  have hInt2 : 0 < (46381641272157470237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29822565111 : Int)-1) * 46381641272157470237 < (1258030821875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4580972084180368929 rfl
  have hInt4 : (1258030821875000000 : Int) * 1099511627776 ≤ (29822565111 : Int) * 46381641272157470237 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41800669187977101307 rfl
  have hBridge5 : (rup q11EdgeS000G027082P03AtanRatio) = N3.frac (29822565111) 1099511627776 := root129_rup_cert (29822565111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P03AtanUp = N3.frac (29822565111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29822565111 : Int) * 1099511627776 = (29822565111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P03AtanRatio) = q11EdgeS000G027082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P03AtanH0 : Rat := ((1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G027082P03AtanH1 : Rat := ((1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G027082P03AtanH2 : Rat := ((19121593186286870687577133811826484976203036892682551175118699168745958637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G027082P03AtanH3 : Rat := ((9037870090946558273334365872005273458636099237839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G027082P03AtanH4 : Rat := ((3322544886813314804489759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G027082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P03AtanP1 : Rat := ((222346347435047328025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G027082P03AtanP2 : Rat := ((49437898217706777506205126971691950400625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G027082P03AtanP3 : Rat := ((10992336093572738218431723111834590927474598102067734540015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G027082P03AtanP4 : Rat := ((2444105780184334967917167840743413706663595862054624386903503680870675098000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G027082P03AtanP5 : Rat := ((543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G027082P03AtanP6 : Rat := ((120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G027082P03AtanH6_exact : hsum (-q11EdgeS000G027082P03AtanDown ^ 2) 6 0 = q11EdgeS000G027082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge8 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (-222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P03AtanH5_exact : hsum (-q11EdgeS000G027082P03AtanDown ^ 2) 5 1 = q11EdgeS000G027082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge8 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (-222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-222346347435047328025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH6)) = q11EdgeS000G027082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P03AtanDown ^ 2) 5 0 q11EdgeS000G027082P03AtanH6 q11EdgeS000G027082P03AtanH5 q11EdgeS000G027082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5710fcc1fdc5f036 : q11EdgeS000G027082P03AtanH4 = N3.frac (3322544886813314804489759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanH4_exact : hsum (-q11EdgeS000G027082P03AtanDown ^ 2) 4 2 = q11EdgeS000G027082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge8 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (-222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P03AtanH4 = N3.frac (3322544886813314804489759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5710fcc1fdc5f036
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-222346347435047328025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-222346347435047328025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH5) = N3.frac (-222346347435047328025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-222346347435047328025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322544886813314804489759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH5)) = N3.frac (3322544886813314804489759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322544886813314804489759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322544886813314804489759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH5)) = q11EdgeS000G027082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P03AtanDown ^ 2) 4 1 q11EdgeS000G027082P03AtanH5 q11EdgeS000G027082P03AtanH4 q11EdgeS000G027082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4c360709f614053 : q11EdgeS000G027082P03AtanH3 = N3.frac (9037870090946558273334365872005273458636099237839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanH3_exact : hsum (-q11EdgeS000G027082P03AtanDown ^ 2) 3 3 = q11EdgeS000G027082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge8 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (-222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P03AtanH3 = N3.frac (9037870090946558273334365872005273458636099237839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4c360709f614053
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P03AtanH4 = N3.frac (3322544886813314804489759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5710fcc1fdc5f036
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-222346347435047328025 : Int) * (3322544886813314804489759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-738755719771933292990575775246817926426195975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH4) = N3.frac (-738755719771933292990575775246817926426195975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-738755719771933292990575775246817926426195975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037870090946558273334365872005273458636099237839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH4)) = N3.frac (9037870090946558273334365872005273458636099237839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037870090946558273334365872005273458636099237839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037870090946558273334365872005273458636099237839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH4)) = q11EdgeS000G027082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P03AtanDown ^ 2) 3 2 q11EdgeS000G027082P03AtanH4 q11EdgeS000G027082P03AtanH3 q11EdgeS000G027082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9561ff855fdadebe : q11EdgeS000G027082P03AtanH2 = N3.frac (19121593186286870687577133811826484976203036892682551175118699168745958637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanH2_exact : hsum (-q11EdgeS000G027082P03AtanDown ^ 2) 2 4 = q11EdgeS000G027082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge8 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (-222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P03AtanH2 = N3.frac (19121593186286870687577133811826484976203036892682551175118699168745958637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9561ff855fdadebe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P03AtanH3 = N3.frac (9037870090946558273334365872005273458636099237839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e4c360709f614053
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-222346347435047328025 : Int) * (9037870090946558273334365872005273458636099237839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2009537403314426238401887681085915598287435634752071158363595925137975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH3) = N3.frac (-2009537403314426238401887681085915598287435634752071158363595925137975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2009537403314426238401887681085915598287435634752071158363595925137975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121593186286870687577133811826484976203036892682551175118699168745958637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH3)) = N3.frac (19121593186286870687577133811826484976203036892682551175118699168745958637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121593186286870687577133811826484976203036892682551175118699168745958637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121593186286870687577133811826484976203036892682551175118699168745958637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH3)) = q11EdgeS000G027082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P03AtanDown ^ 2) 2 3 q11EdgeS000G027082P03AtanH3 q11EdgeS000G027082P03AtanH2 q11EdgeS000G027082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_920d840b5cfe730d : q11EdgeS000G027082P03AtanH1 = N3.frac (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanH1_exact : hsum (-q11EdgeS000G027082P03AtanDown ^ 2) 1 5 = q11EdgeS000G027082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge8 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (-222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P03AtanH1 = N3.frac (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_920d840b5cfe730d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P03AtanH2 = N3.frac (19121593186286870687577133811826484976203036892682551175118699168745958637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9561ff855fdadebe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-222346347435047328025 : Int) * (19121593186286870687577133811826484976203036892682551175118699168745958637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-850323280421954842943860629511786191646424523443826638896048522967662881905353386808804180385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH2) = N3.frac (-850323280421954842943860629511786191646424523443826638896048522967662881905353386808804180385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-850323280421954842943860629511786191646424523443826638896048522967662881905353386808804180385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH2)) = N3.frac (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH2)) = q11EdgeS000G027082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P03AtanDown ^ 2) 1 4 q11EdgeS000G027082P03AtanH2 q11EdgeS000G027082P03AtanH1 q11EdgeS000G027082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16b822abbe582c3b : q11EdgeS000G027082P03AtanH0 = N3.frac (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanH0_exact : hsum (-q11EdgeS000G027082P03AtanDown ^ 2) 0 6 = q11EdgeS000G027082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge8 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (-222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P03AtanH0 = N3.frac (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16b822abbe582c3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P03AtanH1 = N3.frac (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_920d840b5cfe730d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-222346347435047328025 : Int) * (1926544228663836752318189007046920004719387734321817071243004777285363417802969517922973391453791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-428360072415474711884479902413261772773269066662152571923785963840049426346232605918787765650863369866621144806792775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH1) = N3.frac (-428360072415474711884479902413261772773269066662152571923785963840049426346232605918787765650863369866621144806792775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-428360072415474711884479902413261772773269066662152571923785963840049426346232605918787765650863369866621144806792775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH1)) = N3.frac (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P03AtanDown ^ 2)) * q11EdgeS000G027082P03AtanH1)) = q11EdgeS000G027082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P03AtanDown ^ 2) 0 5 q11EdgeS000G027082P03AtanH1 q11EdgeS000G027082P03AtanH0 q11EdgeS000G027082P03AtanH1_exact hBridge33
theorem q11EdgeS000G027082P03AtanP0_exact : (q11EdgeS000G027082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_68dbc5bcfc198e67 : q11EdgeS000G027082P03AtanP1 = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanP1_exact : (q11EdgeS000G027082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P03AtanP1 = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68dbc5bcfc198e67
  have hBridge2 : q11EdgeS000G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge10 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (222346347435047328025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03AtanP0 * (q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222346347435047328025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (222346347435047328025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P03AtanP0 * (q11EdgeS000G027082P03AtanDown ^ 2)) = q11EdgeS000G027082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03AtanDown ^ 2) 0 q11EdgeS000G027082P03AtanP0 q11EdgeS000G027082P03AtanP1 q11EdgeS000G027082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_31e6085661fdc5ac : q11EdgeS000G027082P03AtanP2 = N3.frac (49437898217706777506205126971691950400625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanP2_exact : (q11EdgeS000G027082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P03AtanP2 = N3.frac (49437898217706777506205126971691950400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31e6085661fdc5ac
  have hBridge2 : q11EdgeS000G027082P03AtanP1 = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68dbc5bcfc198e67
  have hBridge3 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge10 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222346347435047328025 : Int) * (222346347435047328025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (49437898217706777506205126971691950400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03AtanP1 * (q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (49437898217706777506205126971691950400625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49437898217706777506205126971691950400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (49437898217706777506205126971691950400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P03AtanP1 * (q11EdgeS000G027082P03AtanDown ^ 2)) = q11EdgeS000G027082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03AtanDown ^ 2) 1 q11EdgeS000G027082P03AtanP1 q11EdgeS000G027082P03AtanP2 q11EdgeS000G027082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60401901c1a74b5b : q11EdgeS000G027082P03AtanP3 = N3.frac (10992336093572738218431723111834590927474598102067734540015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanP3_exact : (q11EdgeS000G027082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P03AtanP3 = N3.frac (10992336093572738218431723111834590927474598102067734540015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_60401901c1a74b5b
  have hBridge2 : q11EdgeS000G027082P03AtanP2 = N3.frac (49437898217706777506205126971691950400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31e6085661fdc5ac
  have hBridge3 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge10 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49437898217706777506205126971691950400625 : Int) * (222346347435047328025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10992336093572738218431723111834590927474598102067734540015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03AtanP2 * (q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (10992336093572738218431723111834590927474598102067734540015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10992336093572738218431723111834590927474598102067734540015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10992336093572738218431723111834590927474598102067734540015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P03AtanP2 * (q11EdgeS000G027082P03AtanDown ^ 2)) = q11EdgeS000G027082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03AtanDown ^ 2) 2 q11EdgeS000G027082P03AtanP2 q11EdgeS000G027082P03AtanP3 q11EdgeS000G027082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6fa759e6273d440a : q11EdgeS000G027082P03AtanP4 = N3.frac (2444105780184334967917167840743413706663595862054624386903503680870675098000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanP4_exact : (q11EdgeS000G027082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P03AtanP4 = N3.frac (2444105780184334967917167840743413706663595862054624386903503680870675098000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6fa759e6273d440a
  have hBridge2 : q11EdgeS000G027082P03AtanP3 = N3.frac (10992336093572738218431723111834590927474598102067734540015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_60401901c1a74b5b
  have hBridge3 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge10 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10992336093572738218431723111834590927474598102067734540015625 : Int) * (222346347435047328025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2444105780184334967917167840743413706663595862054624386903503680870675098000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03AtanP3 * (q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (2444105780184334967917167840743413706663595862054624386903503680870675098000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2444105780184334967917167840743413706663595862054624386903503680870675098000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2444105780184334967917167840743413706663595862054624386903503680870675098000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P03AtanP3 * (q11EdgeS000G027082P03AtanDown ^ 2)) = q11EdgeS000G027082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03AtanDown ^ 2) 3 q11EdgeS000G027082P03AtanP3 q11EdgeS000G027082P03AtanP4 q11EdgeS000G027082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc2561241401234c : q11EdgeS000G027082P03AtanP5 = N3.frac (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanP5_exact : (q11EdgeS000G027082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P03AtanP5 = N3.frac (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc2561241401234c
  have hBridge2 : q11EdgeS000G027082P03AtanP4 = N3.frac (2444105780184334967917167840743413706663595862054624386903503680870675098000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6fa759e6273d440a
  have hBridge3 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge10 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2444105780184334967917167840743413706663595862054624386903503680870675098000390625 : Int) * (222346347435047328025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03AtanP4 * (q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P03AtanP4 * (q11EdgeS000G027082P03AtanDown ^ 2)) = q11EdgeS000G027082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03AtanDown ^ 2) 4 q11EdgeS000G027082P03AtanP4 q11EdgeS000G027082P03AtanP5 q11EdgeS000G027082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fab605d8906ca19c : q11EdgeS000G027082P03AtanP6 = N3.frac (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanP6_exact : (q11EdgeS000G027082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P03AtanP6 = N3.frac (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fab605d8906ca19c
  have hBridge2 : q11EdgeS000G027082P03AtanP5 = N3.frac (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc2561241401234c
  have hBridge3 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14911282555 : Int) * (14911282555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (222346347435047328025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P03AtanDown ^ 2) = (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanDown) := pow_two q11EdgeS000G027082P03AtanDown
  have hBridge10 : (q11EdgeS000G027082P03AtanDown ^ 2) = N3.frac (222346347435047328025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (543437992968873555820397387729113770627260960513320164210419511060021467337793367004771836812509765625 : Int) * (222346347435047328025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P03AtanP5 * (q11EdgeS000G027082P03AtanDown ^ 2)) = N3.frac (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P03AtanP5 * (q11EdgeS000G027082P03AtanDown ^ 2)) = q11EdgeS000G027082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P03AtanDown ^ 2) 5 q11EdgeS000G027082P03AtanP5 q11EdgeS000G027082P03AtanP6 q11EdgeS000G027082P03AtanP5_exact hBridge19
def q11EdgeS000G027082P03AtanSeries : QI := ⟨((7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Rat) / (693 * 2 ^ 507)), ((7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS000G027082P03AtanShifted : QI := ⟨((7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Rat) / (693 * 2 ^ 507)), ((7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS000G027082P03AtanPositive : QI := ⟨((42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517 : Rat) / (66089630126953125 * 2 ^ 507)), ((42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS000G027082P03AtanValue : QI := ⟨((106080848197 : Rat) / 68719476736), ((848646785577 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_30eaeb3311bfd7a7 : q11EdgeS000G027082P03AtanSeries.lo = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_957dc165c6dc0fac : q11EdgeS000G027082P03AtanSeries.hi = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanSeries_exact : atser q11EdgeS000G027082P03AtanRatio = q11EdgeS000G027082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P03AtanRatio q11EdgeS000G027082P03AtanDown q11EdgeS000G027082P03AtanUp q11EdgeS000G027082P03AtanH0 q11EdgeS000G027082P03AtanP6 q11EdgeS000G027082P03AtanSeries
    q11EdgeS000G027082P03AtanDown_exact q11EdgeS000G027082P03AtanUp_exact q11EdgeS000G027082P03AtanH0_exact q11EdgeS000G027082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P03AtanDown = N3.frac (14911282555) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082P03AtanUp = N3.frac (29822565111) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P03AtanH0 = N3.frac (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16b822abbe582c3b
  have hBridge7 : q11EdgeS000G027082P03AtanP6 = N3.frac (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fab605d8906ca19c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14911282555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14911282555 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (14911282555 : Int) * (1747129418750072467311115506619156297710123327057021338044918923101266202583098052431526749171004915131188943481281110457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (26051940423135245486802044411440212330863348413643921768251957344429297224988445927076700146929466302814953229341307991408492177635 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanH0) = N3.frac (26051940423135245486802044411440212330863348413643921768251957344429297224988445927076700146929466302814953229341307991408492177635) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14911282555 : Int) * (120831452794061966629943124703655642771608241598470592449341887482819113155127444958788163898735855318598628304375244140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1801751934143402210598063056035809930787593822241499859870386408053333504210622878815700642283700745965223693281959808127967529296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanP6) = N3.frac (1801751934143402210598063056035809930787593822241499859870386408053333504210622878815700642283700745965223693281959808127967529296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1801751934143402210598063056035809930787593822241499859870386408053333504210622878815700642283700745965223693281959808127967529296875 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (138596302626415554661389465848908456214430294018576912297722031388717961862355606062746203252592365074247976406304600625228271484375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanP6) / (13 : Rat)) = N3.frac (138596302626415554661389465848908456214430294018576912297722031388717961862355606062746203252592365074247976406304600625228271484375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((26051940423135245486802044411440212330863348413643921768251957344429297224988445927076700146929466302814953229341307991408492177635 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (138596302626415554661389465848908456214430294018576912297722031388717961862355606062746203252592365074247976406304600625228271484375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanH0) - ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanP6) / (13 : Rat))) = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((26051940423135245486802044411440212330863348413643921768251957344429297224988445927076700146929466302814953229341307991408492177635 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (138596302626415554661389465848908456214430294018576912297722031388717961862355606062746203252592365074247976406304600625228271484375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (7873715857147566460012121421485869788536744606744090265998564100470369625327444103348196067020708090580413531640593251021476216630772591716069366019565315 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanH0) + ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanP6) / (13 : Rat))) = N3.frac (7873715857147566460012121421485869788536744606744090265998564100470369625327444103348196067020708090580413531640593251021476216630772591716069366019565315) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29822565111 : Int) * 549755813888 - (14911282555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G027082P03AtanUp - q11EdgeS000G027082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((7873715857147566460012121421485869788536744606744090265998564100470369625327444103348196067020708090580413531640593251021476216630772591716069366019565315 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanH0) + ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P03AtanUp - q11EdgeS000G027082P03AtanDown)) = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P03AtanSeries.lo = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30eaeb3311bfd7a7
  have hBridge52 : q11EdgeS000G027082P03AtanSeries.hi = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_957dc165c6dc0fac
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanH0) - ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanP6) / (13 : Rat))) = q11EdgeS000G027082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanH0) + ((q11EdgeS000G027082P03AtanDown * q11EdgeS000G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P03AtanUp - q11EdgeS000G027082P03AtanDown)) = q11EdgeS000G027082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d85c037f7aa9a3a9 : q11EdgeS000G027082P03AtanShifted.lo = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9ac44d2df9c2fec : q11EdgeS000G027082P03AtanShifted.hi = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanShifted_exact : atanS q11EdgeS000G027082P03AtanReduced = q11EdgeS000G027082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P03AtanReduced q11EdgeS000G027082P03AtanRatio q11EdgeS000G027082P03AtanIndex q11EdgeS000G027082P03AtanSeries q11EdgeS000G027082P03AtanShifted
    q11EdgeS000G027082P03AtanIndex_exact q11EdgeS000G027082P03AtanRatio_exact q11EdgeS000G027082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P03AtanSeries.lo = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30eaeb3311bfd7a7
  have hBridge5 : q11EdgeS000G027082P03AtanSeries.hi = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_957dc165c6dc0fac
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P03AtanSeries.lo) = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P03AtanSeries.hi) = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P03AtanShifted.lo = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d85c037f7aa9a3a9
  have hBridge17 : q11EdgeS000G027082P03AtanShifted.hi = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9ac44d2df9c2fec
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P03AtanSeries.lo) = q11EdgeS000G027082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P03AtanSeries.hi) = q11EdgeS000G027082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7ce24f830196964 : q11EdgeS000G027082P03AtanPositive.lo = N3.frac (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d76382f20f7582d : q11EdgeS000G027082P03AtanPositive.hi = N3.frac (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P03AtanPositive_exact : atanP q11EdgeS000G027082P03AtanMagnitude = q11EdgeS000G027082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P03AtanMagnitude q11EdgeS000G027082P03AtanReduced q11EdgeS000G027082P03AtanShifted q11EdgeS000G027082P03AtanPositive
    q11EdgeS000G027082P03AtanReduced_exact q11EdgeS000G027082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P03AtanMagnitude = N3.frac (46381641272157470237) (1258030821875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1258030821875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258030821874999999 rfl
  have hInt7 : (1 : Int) * 1258030821875000000 < (46381641272157470237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45123610450282470236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P03AtanShifted.lo = N3.frac (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d85c037f7aa9a3a9
  have hBridge24 : q11EdgeS000G027082P03AtanShifted.hi = N3.frac (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9ac44d2df9c2fec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (7873715857411649925022983557270470237785604988809981197745002700024250945276221278031069306125123633722869578517272946244515131384989565244602908709660419 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P03AtanShifted.hi) = N3.frac (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (7873715857147566459820026946045657829776058807077503145685363712960622024882801367843432971879483220577447293932500233028568521331634415249502981742221565 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P03AtanShifted.lo) = N3.frac (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P03AtanPositive.lo = N3.frac (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7ce24f830196964
  have hBridge46 : q11EdgeS000G027082P03AtanPositive.hi = N3.frac (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d76382f20f7582d
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P03AtanShifted.hi) = q11EdgeS000G027082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P03AtanShifted.lo) = q11EdgeS000G027082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P03AtanValue_exact : atanI q11EdgeS000G027082P03AtanArgument = q11EdgeS000G027082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P03AtanArgument q11EdgeS000G027082P03AtanMagnitude q11EdgeS000G027082P03AtanPositive q11EdgeS000G027082P03AtanValue
    q11EdgeS000G027082P03AtanMagnitude_exact q11EdgeS000G027082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P03AtanArgument = N3.frac (46381641272157470237) (1258030821875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1258030821875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258030821874999999 rfl
  have hInt7 : (0 : Int) * 1258030821875000000 ≤ (46381641272157470237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46381641272157470237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P03AtanPositive.lo = N3.frac (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7ce24f830196964
  have hBridge10 : q11EdgeS000G027082P03AtanPositive.hi = N3.frac (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d76382f20f7582d
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1697293571152 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26537935200157144281436001608150218777478210277250844474810187553845351439826948154701944737306081319275800379514206512626576947730769301321388470947137364784712559624192 rfl
  have hInt13 : (42746273747514106787518583315988877310259319712653845590801145410742207521164914251865968129316069931193072707357596205695518951780513998736152119367304877161848651089517 : Int) * 1099511627776 < ((1697293571152 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1153223140565833207811318459007083621034154687444515621770878340815546032199900802013218519308317861700328430305118795105204775734789504659527906243262635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P03AtanPositive.lo) = N3.frac (1697293571152) 1099511627776 := root129_rdn_cert (1697293571152 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1697293571154 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26537935372533462860411972134533338205026311890371282644130238300961143213189800514808866277998996477684351034183847464642967708222617803203104764134779016168480067026943 rfl
  have hInt17 : (42746273747539291749472201443205112399580246004698433186554888016650091071410680824605152851799422751754219466002955028040824191667523675925894013573415826060832822819219 : Int) * 1099511627776 ≤ (1697293571154 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1153222968189514628835347932623964193486053074324077452450827593699754258837048441906296978615402703291777775635477843088814015242941002777811613055620983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS000G027082P03AtanPositive.hi) = N3.frac (1697293571154) 1099511627776 := root129_rup_cert (1697293571154 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P03AtanValue.lo = N3.frac (106080848197) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G027082P03AtanValue.hi = N3.frac (848646785577) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697293571152 : Int) * 68719476736 = (106080848197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P03AtanPositive.lo) = q11EdgeS000G027082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697293571154 : Int) * 549755813888 = (848646785577 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P03AtanPositive.hi) = q11EdgeS000G027082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P03 : EV := ⟨⟨((-745779566509 : Rat) / 1099511627776), ((-745779566503 : Rat) / 1099511627776)⟩, ⟨((1269119410431 : Rat) / 2199023255552), ((317279852609 : Rat) / 549755813888)⟩, ⟨((106080848197 : Rat) / 68719476736), ((848646785577 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G027082P03AtU_exact : edge q11EdgeS000G027082P03U q11EdgeS000G027082Y = q11EdgeS000G027082P03 := by
  refine q11Edge082_exact q11EdgeS000G027082P03U q11EdgeS000G027082Y q11EdgeS000G027082P03LogArgument q11EdgeS000G027082P03AtanArgument q11EdgeS000G027082P03LogValue q11EdgeS000G027082P03AtanValue q11EdgeS000G027082P03
    q11EdgeS000G027082P03LogArgument_exact q11EdgeS000G027082P03AtanArgument_exact q11EdgeS000G027082P03LogValue_exact q11EdgeS000G027082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P03U = N3.frac (139144923816472410711) (78159766748616601250) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (78159766748616601250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78159766748616601249 rfl
  have hInt18 : (0 : Int) * 78159766748616601250 ≤ (139144923816472410711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139144923816472410711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P03LogValue.lo = N3.frac (1269119410431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082P03LogValue.hi = N3.frac (317279852609) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269119410431 : Int) * (2199023255552 : Int) = (1269119410431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.lo) = N3.frac (1269119410431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317279852609 : Int) * (549755813888 : Int) = (317279852609 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.hi) = N3.frac (317279852609) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P03AtanValue.lo = N3.frac (106080848197) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G027082P03AtanValue.hi = N3.frac (848646785577) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269119410431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929903845121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929903845121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139144923816472410711 : Int) * (-929903845121 : Int) * (171875144728727836473048432640000 : Int) = (-129391399686006304838371245491031 : Int) * 78159766748616601250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129391399686006304838371245491031) (171875144728727836473048432640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134277456819318622244569088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (106080848197 : Int) * (134277456819318622244569088 : Int) = (10008973248185176643203125 : Int) * 62527813398893281 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.lo) = N3.frac (10008973248185176643203125) (134277456819318622244569088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134277456819318622244569088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129391399686006304838371245491031 : Int) * 134277456819318622244569088 + (10008973248185176643203125 : Int) * 171875144728727836473048432640000) * (171875144728727836473048432640000 : Int) = (-116579913928329278735071245491031 : Int) * 171875144728727836473048432640000 * 134277456819318622244569088 := rfl
  have hBridge57 : ((q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.lo)) = N3.frac (-116579913928329278735071245491031) (171875144728727836473048432640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317279852609 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232475961279 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232475961279) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78159766748616601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42968786182181959118262108160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139144923816472410711 : Int) * (-232475961279 : Int) * (42968786182181959118262108160000 : Int) = (-32347849921327645054822220859369 : Int) * 78159766748616601250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.hi) - (1 : Rat))) = N3.frac (-32347849921327645054822220859369) (42968786182181959118262108160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (848646785577 : Int) * (1074219654554548977956552704 : Int) = (80071785985575765457265625 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.hi) = N3.frac (80071785985575765457265625) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42968786182181959118262108160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42968786182181959118262108160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32347849921327645054822220859369 : Int) * 1074219654554548977956552704 + (80071785985575765457265625 : Int) * 42968786182181959118262108160000) * (42968786182181959118262108160000 : Int) = (-29144978481904614436531595859369 : Int) * 42968786182181959118262108160000 * 1074219654554548977956552704 := rfl
  have hBridge77 : ((q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.hi)) = N3.frac (-29144978481904614436531595859369) (42968786182181959118262108160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171875144728727836473048432640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-745779566509 : Int) * 171875144728727836473048432640000 ≤ (-116579913928329278735071245491031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138982421793292166845891235282944 rfl
  have hInt80 : (-116579913928329278735071245491031 : Int) * 1099511627776 < ((-745779566509 : Int)+1) * 171875144728727836473048432640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32892722935435669627157197357055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.lo))) = N3.frac (-745779566509) 1099511627776 := root129_rdn_cert (-745779566509 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42968786182181959118262108160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-745779566503 : Int)-1) * 42968786182181959118262108160000 < (-29144978481904614436531595859369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15290660190441090424170302406655 rfl
  have hInt84 : (-29144978481904614436531595859369 : Int) * 1099511627776 ≤ (-745779566503 : Int) * 42968786182181959118262108160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27678125991740868694091805753344 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.hi))) = N3.frac (-745779566503) 1099511627776 := root129_rup_cert (-745779566503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P03.g.lo = N3.frac (-745779566509) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-745779566509 : Int) * 1099511627776 = (-745779566509 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.lo))) = q11EdgeS000G027082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P03.g.hi = N3.frac (-745779566503) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-745779566503 : Int) * 1099511627776 = (-745779566503 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P03AtanValue.hi))) = q11EdgeS000G027082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P03.l.lo = N3.frac (1269119410431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269119410431 : Int) * 2199023255552 = (1269119410431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.lo) = q11EdgeS000G027082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P03.l.hi = N3.frac (317279852609) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317279852609 : Int) * 549755813888 = (317279852609 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P03LogValue.hi) = q11EdgeS000G027082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P03.a.lo = N3.frac (106080848197) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106080848197 : Int) * 68719476736 = (106080848197 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G027082P03AtanValue.lo = q11EdgeS000G027082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P03.a.hi = N3.frac (848646785577) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848646785577 : Int) * 549755813888 = (848646785577 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G027082P03AtanValue.hi = q11EdgeS000G027082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P03_exact : edge (q11EdgeS000G027082X - pinnedEdge 3) q11EdgeS000G027082Y = q11EdgeS000G027082P03 := by
  rw [q11EdgeS000G027082P03U_exact]
  exact q11EdgeS000G027082P03AtU_exact

end Li2Lean.P0.Q11Data
end
