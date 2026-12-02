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
def q11EdgeS000G027082P06U : Rat := ((439340045142964740969 : Rat) / 312639066994466405000)
def q11EdgeS000G027082P06LogArgument : Rat := ((193247575649247694750812774370333267058961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082P06AtanArgument : Rat := ((146446681714321580323 : Rat) / 5032123287500000000)
theorem q11EdgeS000G027082P06U_exact : q11EdgeS000G027082X - pinnedEdge 6 = q11EdgeS000G027082P06U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (32 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (439340045142964740969 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 6) = N3.frac (439340045142964740969) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P06U = N3.frac (439340045142964740969) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (439340045142964740969 : Int) * 312639066994466405000 = (439340045142964740969 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 6) = q11EdgeS000G027082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P06LogArgument_exact : q11EdgeS000G027082P06U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P06LogArgument := by
  have hBridge1 : q11EdgeS000G027082P06U = N3.frac (439340045142964740969) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (439340045142964740969 : Int) * (439340045142964740969 : Int) * (97743186211170453044118890673624025000000 : Int) = (193019675266222296481906524370333267058961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082P06U * q11EdgeS000G027082P06U) = N3.frac (193019675266222296481906524370333267058961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06U ^ 2) = (q11EdgeS000G027082P06U * q11EdgeS000G027082P06U) := pow_two q11EdgeS000G027082P06U
  have hBridge8 : (q11EdgeS000G027082P06U ^ 2) = N3.frac (193019675266222296481906524370333267058961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((193019675266222296481906524370333267058961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (193247575649247694750812774370333267058961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P06U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (193247575649247694750812774370333267058961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P06LogArgument = N3.frac (193247575649247694750812774370333267058961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193247575649247694750812774370333267058961 : Int) * 97743186211170453044118890673624025000000 = (193247575649247694750812774370333267058961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082P06U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P06AtanArgument_exact : q11EdgeS000G027082P06U / q11EdgeS000G027082Y = q11EdgeS000G027082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P06U = N3.frac (439340045142964740969) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (439340045142964740969 : Int) * 62527813398893281 * (5032123287500000000 : Int) = (146446681714321580323 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P06U / q11EdgeS000G027082Y) = N3.frac (146446681714321580323) (5032123287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P06AtanArgument = N3.frac (146446681714321580323) (5032123287500000000) := rfl
  have hInt10 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (146446681714321580323 : Int) * 5032123287500000000 = (146446681714321580323 : Int) * 5032123287500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P06U / q11EdgeS000G027082Y) = q11EdgeS000G027082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P06LogK : Int := 1
def q11EdgeS000G027082P06LogDown : Rat := ((1086919532205 : Rat) / 1099511627776)
def q11EdgeS000G027082P06LogUp : Rat := ((543459766103 : Rat) / 549755813888)
def q11EdgeS000G027082P06LogY : Rat := ((-12592095571 : Rat) / 2186431159981)
theorem q11EdgeS000G027082P06LogK_exact : logRed q11EdgeS000G027082P06LogArgument = q11EdgeS000G027082P06LogK := by
  have hBridge1 : q11EdgeS000G027082P06LogArgument = N3.frac (193247575649247694750812774370333267058961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-46927677596387003263017218479646826953359 : Int) * 193247575649247694750812774370333267058961 + (92780481974045814604895610950233453227274 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P06LogArgument.num = (193247575649247694750812774370333267058961 : Int) ∧ q11EdgeS000G027082P06LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (-46927677596387003263017218479646826953359) (92780481974045814604895610950233453227274) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193247575649247694750812774370333267058961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193247575649247694750812774370333267058961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193247575649247694750812774370333267058961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195486372422340906088237781347248050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193247575649247694750812774370333267058961 : Int) * 1 * (195486372422340906088237781347248050000000 : Int) = (193247575649247694750812774370333267058961 : Int) * 97743186211170453044118890673624025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P06LogArgument / pow2z (1 : Int)) = N3.frac (193247575649247694750812774370333267058961) (195486372422340906088237781347248050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195486372422340906088237781347248050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195486372422340906088237781347248049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193247575649247694750812774370333267058961 : Int) * 3 ≤ (4 : Int) * 195486372422340906088237781347248050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202202762741620540100512802277992398823117 rfl
  have hBridge42 : (q11EdgeS000G027082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195486372422340906088237781347248050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195486372422340906088237781347248049999999 rfl
  have hInt45 : (2 : Int) * 195486372422340906088237781347248050000000 ≤ (193247575649247694750812774370333267058961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188769982103061272075962760416503701176883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193247575649247694750812774370333267058961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G027082P06LogDown_exact : rdn (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK) = q11EdgeS000G027082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogArgument = N3.frac (193247575649247694750812774370333267058961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195486372422340906088237781347248050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193247575649247694750812774370333267058961 : Int) * 1 * (195486372422340906088237781347248050000000 : Int) = (193247575649247694750812774370333267058961 : Int) * 97743186211170453044118890673624025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK) = N3.frac (193247575649247694750812774370333267058961) (195486372422340906088237781347248050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195486372422340906088237781347248050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086919532205 : Int) * 195486372422340906088237781347248050000000 ≤ (193247575649247694750812774370333267058961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126842548818478492181818737503879027300736 rfl
  have hInt18 : (193247575649247694750812774370333267058961 : Int) * 1099511627776 < ((1086919532205 : Int)+1) * 195486372422340906088237781347248050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68643823603862413906419043843369022699263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK)) = N3.frac (1086919532205) 1099511627776 := root129_rdn_cert (1086919532205 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P06LogDown = N3.frac (1086919532205) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086919532205 : Int) * 1099511627776 = (1086919532205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK)) = q11EdgeS000G027082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P06LogUp_exact : rup (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK) = q11EdgeS000G027082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogArgument = N3.frac (193247575649247694750812774370333267058961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195486372422340906088237781347248050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193247575649247694750812774370333267058961 : Int) * 1 * (195486372422340906088237781347248050000000 : Int) = (193247575649247694750812774370333267058961 : Int) * 97743186211170453044118890673624025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK) = N3.frac (193247575649247694750812774370333267058961) (195486372422340906088237781347248050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195486372422340906088237781347248050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086919532206 : Int)-1) * 195486372422340906088237781347248050000000 < (193247575649247694750812774370333267058961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126842548818478492181818737503879027300735 rfl
  have hInt18 : (193247575649247694750812774370333267058961 : Int) * 1099511627776 ≤ (1086919532206 : Int) * 195486372422340906088237781347248050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68643823603862413906419043843369022699264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK)) = N3.frac (1086919532206) 1099511627776 := root129_rup_cert (1086919532206 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P06LogUp = N3.frac (543459766103) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086919532206 : Int) * 549755813888 = (543459766103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P06LogArgument / pow2z q11EdgeS000G027082P06LogK)) = q11EdgeS000G027082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P06LogY_exact : logCoordinate q11EdgeS000G027082P06LogDown = q11EdgeS000G027082P06LogY := by
  have hBridge1 : q11EdgeS000G027082P06LogDown = N3.frac (1086919532205) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086919532205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12592095571 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P06LogDown - (1 : Rat)) = N3.frac (-12592095571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086919532205 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186431159981 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P06LogDown + (1 : Rat)) = N3.frac (2186431159981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12592095571 : Int) * 1099511627776 * (2186431159981 : Int) = (-12592095571 : Int) * 1099511627776 * (2186431159981 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P06LogDown - (1 : Rat)) / (q11EdgeS000G027082P06LogDown + (1 : Rat))) = N3.frac (-12592095571) (2186431159981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P06LogDown = ((q11EdgeS000G027082P06LogDown - (1 : Rat)) / (q11EdgeS000G027082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P06LogDown = N3.frac (-12592095571) (2186431159981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt23 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12592095571 : Int) * 2186431159981 = (-12592095571 : Int) * 2186431159981 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P06LogDown = q11EdgeS000G027082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P06LogH0 : Rat := ((786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108 : Rat) / 786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315)
def q11EdgeS000G027082P06LogH1 : Rat := ((54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873 : Rat) / 164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915)
def q11EdgeS000G027082P06LogH2 : Rat := ((6882808514772180167324307898724303825763283943903879007475206096315469967648 : Rat) / 34413227244697484205626190616182510307133836940661614114710482048458071852515)
def q11EdgeS000G027082P06LogH3 : Rat := ((205682312148556092661240440138971545025752525468669 : Rat) / 1439739042165960326126591031823925173254390545330223)
def q11EdgeS000G027082P06LogH4 : Rat := ((4780610948957481468678940 : Rat) / 43024330956022750943283249)
def q11EdgeS000G027082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P06LogP1 : Rat := ((158560870869197816041 : Rat) / 4780481217335861215920361)
def q11EdgeS000G027082P06LogP2 : Rat := ((25141549770798424582626674750444076913681 : Rat) / 22853000669300957557564937013078177353244294370321)
def q11EdgeS000G027082P06LogP3 : Rat := ((3986466026659078949114767197699998366096204610745752874156921 : Rat) / 109248340459357092716273621003754000975028053779878140046699943010978005881)
def q11EdgeS000G027082P06LogP4 : Rat := ((632097524877534315664037522949926758429776964897947351090604828814764442324969761 : Rat) / 522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041)
def q11EdgeS000G027082P06LogP5 : Rat := ((100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201 : Rat) / 2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801)
def q11EdgeS000G027082P06LogP6 : Rat := ((15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241 : Rat) / 11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161)
theorem q11EdgeS000G027082P06LogH6_exact : hsum (q11EdgeS000G027082P06LogY ^ 2) 6 0 = q11EdgeS000G027082P06LogH6 := by
  have hBridge1 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt2 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge6 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge8 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P06LogH5_exact : hsum (q11EdgeS000G027082P06LogY ^ 2) 5 1 = q11EdgeS000G027082P06LogH5 := by
  have hBridge1 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt2 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge6 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge8 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158560870869197816041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4780481217335861215920361 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH6)) = q11EdgeS000G027082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 5 0 q11EdgeS000G027082P06LogH6 q11EdgeS000G027082P06LogH5 q11EdgeS000G027082P06LogH6_exact hBridge32
theorem q11EdgeS000G027082P06LogH4_exact : hsum (q11EdgeS000G027082P06LogY ^ 2) 4 2 = q11EdgeS000G027082P06LogH4 := by
  have hBridge1 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt2 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge6 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge8 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogH4 = N3.frac (4780610948957481468678940) (43024330956022750943283249) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158560870869197816041 : Int) * (1 : Int) * (4780481217335861215920361 : Int) = (14414624624472528731 : Int) * 4780481217335861215920361 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH5) = N3.frac (14414624624472528731) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43024330956022750943283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4780481217335861215920361 + (14414624624472528731 : Int) * 9) * (43024330956022750943283249 : Int) = (4780610948957481468678940 : Int) * 9 * 4780481217335861215920361 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH5)) = N3.frac (4780610948957481468678940) (43024330956022750943283249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43024330956022750943283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43024330956022750943283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4780610948957481468678940 : Int) * 43024330956022750943283249 = (4780610948957481468678940 : Int) * 43024330956022750943283249 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH5)) = q11EdgeS000G027082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 4 1 q11EdgeS000G027082P06LogH5 q11EdgeS000G027082P06LogH4 q11EdgeS000G027082P06LogH5_exact hBridge32
theorem q11EdgeS000G027082P06LogH3_exact : hsum (q11EdgeS000G027082P06LogY ^ 2) 3 3 = q11EdgeS000G027082P06LogH3 := by
  have hBridge1 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt2 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge6 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge8 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogH3 = N3.frac (205682312148556092661240440138971545025752525468669) (1439739042165960326126591031823925173254390545330223) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P06LogH4 = N3.frac (4780610948957481468678940) (43024330956022750943283249) := rfl
  have hInt19 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43024330956022750943283249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205677006023708618018084433117703596179198649332889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158560870869197816041 : Int) * (4780610948957481468678940 : Int) * (205677006023708618018084433117703596179198649332889 : Int) = (758017835353520450858145895421263793410876540 : Int) * 4780481217335861215920361 * 43024330956022750943283249 := rfl
  have hBridge23 : ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH4) = N3.frac (758017835353520450858145895421263793410876540) (205677006023708618018084433117703596179198649332889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205677006023708618018084433117703596179198649332889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1439739042165960326126591031823925173254390545330223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205677006023708618018084433117703596179198649332889 + (758017835353520450858145895421263793410876540 : Int) * 7) * (1439739042165960326126591031823925173254390545330223 : Int) = (205682312148556092661240440138971545025752525468669 : Int) * 7 * 205677006023708618018084433117703596179198649332889 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH4)) = N3.frac (205682312148556092661240440138971545025752525468669) (1439739042165960326126591031823925173254390545330223) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1439739042165960326126591031823925173254390545330223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1439739042165960326126591031823925173254390545330223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205682312148556092661240440138971545025752525468669 : Int) * 1439739042165960326126591031823925173254390545330223 = (205682312148556092661240440138971545025752525468669 : Int) * 1439739042165960326126591031823925173254390545330223 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH4)) = q11EdgeS000G027082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 3 2 q11EdgeS000G027082P06LogH4 q11EdgeS000G027082P06LogH3 q11EdgeS000G027082P06LogH4_exact hBridge32
theorem q11EdgeS000G027082P06LogH2_exact : hsum (q11EdgeS000G027082P06LogY ^ 2) 2 4 = q11EdgeS000G027082P06LogH2 := by
  have hBridge1 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt2 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge6 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge8 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogH2 = N3.frac (6882808514772180167324307898724303825763283943903879007475206096315469967648) (34413227244697484205626190616182510307133836940661614114710482048458071852515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P06LogH3 = N3.frac (205682312148556092661240440138971545025752525468669) (1439739042165960326126591031823925173254390545330223) := rfl
  have hInt19 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1439739042165960326126591031823925173254390545330223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6882645448939496841125238123236502061426767388132322822942096409691614370503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158560870869197816041 : Int) * (205682312148556092661240440138971545025752525468669 : Int) * (6882645448939496841125238123236502061426767388132322822942096409691614370503 : Int) = (32613166536665239813955097560352867303311154311236906621937324771119429 : Int) * 4780481217335861215920361 * 1439739042165960326126591031823925173254390545330223 := rfl
  have hBridge23 : ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH3) = N3.frac (32613166536665239813955097560352867303311154311236906621937324771119429) (6882645448939496841125238123236502061426767388132322822942096409691614370503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6882645448939496841125238123236502061426767388132322822942096409691614370503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34413227244697484205626190616182510307133836940661614114710482048458071852515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6882645448939496841125238123236502061426767388132322822942096409691614370503 + (32613166536665239813955097560352867303311154311236906621937324771119429 : Int) * 5) * (34413227244697484205626190616182510307133836940661614114710482048458071852515 : Int) = (6882808514772180167324307898724303825763283943903879007475206096315469967648 : Int) * 5 * 6882645448939496841125238123236502061426767388132322822942096409691614370503 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH3)) = N3.frac (6882808514772180167324307898724303825763283943903879007475206096315469967648) (34413227244697484205626190616182510307133836940661614114710482048458071852515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34413227244697484205626190616182510307133836940661614114710482048458071852515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34413227244697484205626190616182510307133836940661614114710482048458071852515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6882808514772180167324307898724303825763283943903879007475206096315469967648 : Int) * 34413227244697484205626190616182510307133836940661614114710482048458071852515 = (6882808514772180167324307898724303825763283943903879007475206096315469967648 : Int) * 34413227244697484205626190616182510307133836940661614114710482048458071852515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH3)) = q11EdgeS000G027082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 2 3 q11EdgeS000G027082P06LogH3 q11EdgeS000G027082P06LogH2 q11EdgeS000G027082P06LogH3_exact hBridge32
theorem q11EdgeS000G027082P06LogH1_exact : hsum (q11EdgeS000G027082P06LogY ^ 2) 1 5 = q11EdgeS000G027082P06LogH1 := by
  have hBridge1 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt2 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge6 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge8 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogH1 = N3.frac (54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873) (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P06LogH2 = N3.frac (6882808514772180167324307898724303825763283943903879007475206096315469967648) (34413227244697484205626190616182510307133836940661614114710482048458071852515) := rfl
  have hInt19 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34413227244697484205626190616182510307133836940661614114710482048458071852515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158560870869197816041 : Int) * (6882808514772180167324307898724303825763283943903879007475206096315469967648 : Int) * (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) = (1091344112128206868396065720672059880900365411524017645685417970986840564902914326602166525441568 : Int) * 4780481217335861215920361 * 34413227244697484205626190616182510307133836940661614114710482048458071852515 := rfl
  have hBridge23 : ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH2) = N3.frac (1091344112128206868396065720672059880900365411524017645685417970986840564902914326602166525441568) (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 + (1091344112128206868396065720672059880900365411524017645685417970986840564902914326602166525441568 : Int) * 3) * (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) = (54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873 : Int) * 3 * 164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH2)) = N3.frac (54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873) (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873 : Int) * 164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 = (54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873 : Int) * 164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH2)) = q11EdgeS000G027082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 1 4 q11EdgeS000G027082P06LogH2 q11EdgeS000G027082P06LogH1 q11EdgeS000G027082P06LogH2_exact hBridge32
theorem q11EdgeS000G027082P06LogH0_exact : hsum (q11EdgeS000G027082P06LogY ^ 2) 0 6 = q11EdgeS000G027082P06LogH0 := by
  have hBridge1 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt2 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge6 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge8 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P06LogH0 = N3.frac (786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108) (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P06LogH1 = N3.frac (54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873) (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915) := rfl
  have hInt19 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (158560870869197816041 : Int) * (54838353501174479686301049917995368807983964230470835630833032333518177508979643770426238224517960873 : Int) * (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) = (8695217088179148619362405228728165708531697027084331400526597947005130612453782941308536635287480255083044520790289763793 : Int) * 4780481217335861215920361 * 164511786471187054438297961556824090244309191595177934839562040746641572005244222568298908173977557915 := rfl
  have hBridge23 : ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH1) = N3.frac (8695217088179148619362405228728165708531697027084331400526597947005130612453782941308536635287480255083044520790289763793) (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 + (8695217088179148619362405228728165708531697027084331400526597947005130612453782941308536635287480255083044520790289763793 : Int) * 1) * (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) = (786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108 : Int) * 1 * 786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH1)) = N3.frac (786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108) (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108 : Int) * 786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 = (786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108 : Int) * 786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P06LogY ^ 2) * q11EdgeS000G027082P06LogH1)) = q11EdgeS000G027082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 0 5 q11EdgeS000G027082P06LogH1 q11EdgeS000G027082P06LogH0 q11EdgeS000G027082P06LogH1_exact hBridge32
theorem q11EdgeS000G027082P06LogP0_exact : (q11EdgeS000G027082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P06LogP0 := by
  have hBridge1 : q11EdgeS000G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P06LogP1_exact : (q11EdgeS000G027082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P06LogP1 := by
  have hBridge1 : q11EdgeS000G027082P06LogP1 = N3.frac (158560870869197816041) (4780481217335861215920361) := rfl
  have hBridge2 : q11EdgeS000G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt4 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge8 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge10 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (158560870869197816041 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 1 * 4780481217335861215920361 := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogP0 * (q11EdgeS000G027082P06LogY ^ 2)) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158560870869197816041 : Int) * 4780481217335861215920361 = (158560870869197816041 : Int) * 4780481217335861215920361 := rfl
  have hBridge19 : (q11EdgeS000G027082P06LogP0 * (q11EdgeS000G027082P06LogY ^ 2)) = q11EdgeS000G027082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 0 q11EdgeS000G027082P06LogP0 q11EdgeS000G027082P06LogP1 q11EdgeS000G027082P06LogP0_exact hBridge19
theorem q11EdgeS000G027082P06LogP2_exact : (q11EdgeS000G027082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P06LogP2 := by
  have hBridge1 : q11EdgeS000G027082P06LogP2 = N3.frac (25141549770798424582626674750444076913681) (22853000669300957557564937013078177353244294370321) := rfl
  have hBridge2 : q11EdgeS000G027082P06LogP1 = N3.frac (158560870869197816041) (4780481217335861215920361) := rfl
  have hBridge3 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt4 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge8 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge10 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge9.trans hBridge8
  have hInt11 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22853000669300957557564937013078177353244294370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158560870869197816041 : Int) * (158560870869197816041 : Int) * (22853000669300957557564937013078177353244294370321 : Int) = (25141549770798424582626674750444076913681 : Int) * 4780481217335861215920361 * 4780481217335861215920361 := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogP1 * (q11EdgeS000G027082P06LogY ^ 2)) = N3.frac (25141549770798424582626674750444076913681) (22853000669300957557564937013078177353244294370321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22853000669300957557564937013078177353244294370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22853000669300957557564937013078177353244294370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25141549770798424582626674750444076913681 : Int) * 22853000669300957557564937013078177353244294370321 = (25141549770798424582626674750444076913681 : Int) * 22853000669300957557564937013078177353244294370321 := rfl
  have hBridge19 : (q11EdgeS000G027082P06LogP1 * (q11EdgeS000G027082P06LogY ^ 2)) = q11EdgeS000G027082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 1 q11EdgeS000G027082P06LogP1 q11EdgeS000G027082P06LogP2 q11EdgeS000G027082P06LogP1_exact hBridge19
theorem q11EdgeS000G027082P06LogP3_exact : (q11EdgeS000G027082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P06LogP3 := by
  have hBridge1 : q11EdgeS000G027082P06LogP3 = N3.frac (3986466026659078949114767197699998366096204610745752874156921) (109248340459357092716273621003754000975028053779878140046699943010978005881) := rfl
  have hBridge2 : q11EdgeS000G027082P06LogP2 = N3.frac (25141549770798424582626674750444076913681) (22853000669300957557564937013078177353244294370321) := rfl
  have hBridge3 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt4 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge8 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge10 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge9.trans hBridge8
  have hInt11 : (22853000669300957557564937013078177353244294370321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109248340459357092716273621003754000975028053779878140046699943010978005881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25141549770798424582626674750444076913681 : Int) * (158560870869197816041 : Int) * (109248340459357092716273621003754000975028053779878140046699943010978005881 : Int) = (3986466026659078949114767197699998366096204610745752874156921 : Int) * 22853000669300957557564937013078177353244294370321 * 4780481217335861215920361 := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogP2 * (q11EdgeS000G027082P06LogY ^ 2)) = N3.frac (3986466026659078949114767197699998366096204610745752874156921) (109248340459357092716273621003754000975028053779878140046699943010978005881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109248340459357092716273621003754000975028053779878140046699943010978005881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109248340459357092716273621003754000975028053779878140046699943010978005881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3986466026659078949114767197699998366096204610745752874156921 : Int) * 109248340459357092716273621003754000975028053779878140046699943010978005881 = (3986466026659078949114767197699998366096204610745752874156921 : Int) * 109248340459357092716273621003754000975028053779878140046699943010978005881 := rfl
  have hBridge19 : (q11EdgeS000G027082P06LogP2 * (q11EdgeS000G027082P06LogY ^ 2)) = q11EdgeS000G027082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 2 q11EdgeS000G027082P06LogP2 q11EdgeS000G027082P06LogP3 q11EdgeS000G027082P06LogP2_exact hBridge19
theorem q11EdgeS000G027082P06LogP4_exact : (q11EdgeS000G027082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P06LogP4 := by
  have hBridge1 : q11EdgeS000G027082P06LogP4 = N3.frac (632097524877534315664037522949926758429776964897947351090604828814764442324969761) (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041) := rfl
  have hBridge2 : q11EdgeS000G027082P06LogP3 = N3.frac (3986466026659078949114767197699998366096204610745752874156921) (109248340459357092716273621003754000975028053779878140046699943010978005881) := rfl
  have hBridge3 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt4 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge8 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge10 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge9.trans hBridge8
  have hInt11 : (109248340459357092716273621003754000975028053779878140046699943010978005881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3986466026659078949114767197699998366096204610745752874156921 : Int) * (158560870869197816041 : Int) * (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 : Int) = (632097524877534315664037522949926758429776964897947351090604828814764442324969761 : Int) * 109248340459357092716273621003754000975028053779878140046699943010978005881 * 4780481217335861215920361 := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogP3 * (q11EdgeS000G027082P06LogY ^ 2)) = N3.frac (632097524877534315664037522949926758429776964897947351090604828814764442324969761) (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (632097524877534315664037522949926758429776964897947351090604828814764442324969761 : Int) * 522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 = (632097524877534315664037522949926758429776964897947351090604828814764442324969761 : Int) * 522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 := rfl
  have hBridge19 : (q11EdgeS000G027082P06LogP3 * (q11EdgeS000G027082P06LogY ^ 2)) = q11EdgeS000G027082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 3 q11EdgeS000G027082P06LogP3 q11EdgeS000G027082P06LogP4 q11EdgeS000G027082P06LogP3_exact hBridge19
theorem q11EdgeS000G027082P06LogP5_exact : (q11EdgeS000G027082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P06LogP5 := by
  have hBridge1 : q11EdgeS000G027082P06LogP5 = N3.frac (100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201) (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801) := rfl
  have hBridge2 : q11EdgeS000G027082P06LogP4 = N3.frac (632097524877534315664037522949926758429776964897947351090604828814764442324969761) (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041) := rfl
  have hBridge3 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt4 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge8 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge10 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge9.trans hBridge8
  have hInt11 : (522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (632097524877534315664037522949926758429776964897947351090604828814764442324969761 : Int) * (158560870869197816041 : Int) * (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 : Int) = (100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201 : Int) * 522259639591070014089834798593092349981933941571993443935117589671878006365854674819996533885643041 * 4780481217335861215920361 := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogP4 * (q11EdgeS000G027082P06LogY ^ 2)) = N3.frac (100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201) (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201 : Int) * 2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 = (100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201 : Int) * 2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 := rfl
  have hBridge19 : (q11EdgeS000G027082P06LogP4 * (q11EdgeS000G027082P06LogY ^ 2)) = q11EdgeS000G027082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 4 q11EdgeS000G027082P06LogP4 q11EdgeS000G027082P06LogP5 q11EdgeS000G027082P06LogP4_exact hBridge19
theorem q11EdgeS000G027082P06LogP6_exact : (q11EdgeS000G027082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P06LogP6 := by
  have hBridge1 : q11EdgeS000G027082P06LogP6 = N3.frac (15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241) (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161) := rfl
  have hBridge2 : q11EdgeS000G027082P06LogP5 = N3.frac (100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201) (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801) := rfl
  have hBridge3 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hInt4 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge8 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge10 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge9.trans hBridge8
  have hInt11 : (2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100225934018846272695018910511800264885257023688246717555147106494824895539673947832579090662565736201 : Int) * (158560870869197816041 : Int) * (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 : Int) = (15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241 : Int) * 2496652397637706520867566887543211828877516229359764741966803636563950435436011861626449285660778900005888469730079129857801 * 4780481217335861215920361 := rfl
  have hBridge15 : (q11EdgeS000G027082P06LogP5 * (q11EdgeS000G027082P06LogY ^ 2)) = N3.frac (15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241) (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241 : Int) * 11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 = (15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241 : Int) * 11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 := rfl
  have hBridge19 : (q11EdgeS000G027082P06LogP5 * (q11EdgeS000G027082P06LogY ^ 2)) = q11EdgeS000G027082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06LogY ^ 2) 5 q11EdgeS000G027082P06LogP5 q11EdgeS000G027082P06LogP6 q11EdgeS000G027082P06LogP5_exact hBridge19
def q11EdgeS000G027082P06LogPositive : QI := ⟨((374729314393 : Rat) / 549755813888), ((187364657197 : Rat) / 274877906944)⟩
theorem q11EdgeS000G027082P06LogPositive_exact : logPos q11EdgeS000G027082P06LogArgument q11EdgeS000G027082P06LogK = q11EdgeS000G027082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P06LogArgument q11EdgeS000G027082P06LogK q11EdgeS000G027082P06LogDown q11EdgeS000G027082P06LogUp q11EdgeS000G027082P06LogY q11EdgeS000G027082P06LogH0 q11EdgeS000G027082P06LogP6 q11EdgeS000G027082P06LogPositive
    q11EdgeS000G027082P06LogDown_exact q11EdgeS000G027082P06LogUp_exact q11EdgeS000G027082P06LogY_exact q11EdgeS000G027082P06LogH0_exact q11EdgeS000G027082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P06LogDown = N3.frac (1086919532205) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P06LogUp = N3.frac (543459766103) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082P06LogY = N3.frac (-12592095571) (2186431159981) := rfl
  have hBridge7 : q11EdgeS000G027082P06LogH0 = N3.frac (786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108) (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315) := rfl
  have hBridge8 : q11EdgeS000G027082P06LogP6 = N3.frac (15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241) (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086919532205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086919532204 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186431159981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186431159980 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12592095571 : Int) * 1 < (0 : Int) * 2186431159981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12592095570 rfl
  have hBridge16 : q11EdgeS000G027082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082P06LogY) = N3.frac (12592095571) (2186431159981) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12592095571) (2186431159981))
  have hInt18 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12592095571 : Int) * (786454200472965733221902931981340454262126143945352978050943672115591392292956190195272833519780640982109951009495716194971108 : Int) * (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 : Int) = (-9903106454569977914538291469994151388757246690217587700946948026017214570937857177054928672101050150202367804341697986842168661519762668 : Int) * 2186431159981 * 786445505255877554073283569576111726096417612248325893719543145517644387162343736412331524983145353501854867964974925905207315 := rfl
  have hBridge22 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0) = N3.frac (-9903106454569977914538291469994151388757246690217587700946948026017214570937857177054928672101050150202367804341697986842168661519762668) (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9903106454569977914538291469994151388757246690217587700946948026017214570937857177054928672101050150202367804341697986842168661519762668 : Int) * (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 : Int) = (-19806212909139955829076582939988302777514493380435175401893896052034429141875714354109857344202100300404735608683395973684337323039525336 : Int) * 1 * 1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) = N3.frac (-19806212909139955829076582939988302777514493380435175401893896052034429141875714354109857344202100300404735608683395973684337323039525336) (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26095492946927339763436904215521588695862934801021080056295112858202882652072959966167901649197019107298170506914704714026784112313314975405708613290533035622941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12592095571 : Int) * (15891911381707024354629989478226763542488811647089714758968247923122925878212066556468912484567610676524928449506532200241 : Int) * (26095492946927339763436904215521588695862934801021080056295112858202882652072959966167901649197019107298170506914704714026784112313314975405708613290533035622941 : Int) = (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611 : Int) * 2186431159981 * 11935199893123599903966906789645716503997410746102351953523685394842174072644922090091395865813015411264362789143897677995276177913246179123270586161 := rfl
  have hBridge32 : ((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) = N3.frac (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611) (26095492946927339763436904215521588695862934801021080056295112858202882652072959966167901649197019107298170506914704714026784112313314975405708613290533035622941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186431159981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12592095571 : Int) * (-12592095571 : Int) * (4780481217335861215920361 : Int) = (158560870869197816041 : Int) * 2186431159981 * 2186431159981 := rfl
  have hBridge37 : (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) = N3.frac (158560870869197816041) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082P06LogY ^ 2) = (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogY) := pow_two q11EdgeS000G027082P06LogY
  have hBridge39 : (q11EdgeS000G027082P06LogY ^ 2) = N3.frac (158560870869197816041) (4780481217335861215920361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4780481217335861215920361 - (158560870869197816041 : Int) * 1) * (4780481217335861215920361 : Int) = (4780322656464992018104320 : Int) * 1 * 4780481217335861215920361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2)) = N3.frac (4780322656464992018104320) (4780481217335861215920361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26095492946927339763436904215521588695862934801021080056295112858202882652072959966167901649197019107298170506914704714026784112313314975405708613290533035622941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4780481217335861215920361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26094627401410202109734490674057825024564746309663446780323404269839949126604859637090353954019802935753144391519632573392666153271556576098302018084541478993920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4780322656464992018104320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611 : Int) * 4780481217335861215920361 * (26094627401410202109734490674057825024564746309663446780323404269839949126604859637090353954019802935753144391519632573392666153271556576098302018084541478993920 : Int) = (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611 : Int) * 26095492946927339763436904215521588695862934801021080056295112858202882652072959966167901649197019107298170506914704714026784112313314975405708613290533035622941 * (4780322656464992018104320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))) = N3.frac (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611) (26094627401410202109734490674057825024564746309663446780323404269839949126604859637090353954019802935753144391519632573392666153271556576098302018084541478993920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26094627401410202109734490674057825024564746309663446780323404269839949126604859637090353954019802935753144391519632573392666153271556576098302018084541478993920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611 : Int) * (13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 : Int) = (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611 : Int) * 1 * 26094627401410202109734490674057825024564746309663446780323404269839949126604859637090353954019802935753144391519632573392666153271556576098302018084541478993920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2)))) = N3.frac (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611) (13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G027082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G027082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G027082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543459766103 : Int) * 1099511627776 - (1086919532205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G027082P06LogUp - q11EdgeS000G027082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086919532205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086919532205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086919532205 : Int) = (1 : Int) * 1099511627776 * (1086919532205 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082P06LogUp - q11EdgeS000G027082P06LogDown) / q11EdgeS000G027082P06LogDown) = N3.frac (1) (1086919532205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (54798717542961424430442430415521432551585967250293238238679148966663893165870205237889743303441586165081603222191228404124598921870268809806434237977537105887232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19806212909139955829076582939988302777514493380435175401893896052034429141875714354109857344202100300404735608683395973684337323039525336 : Int) * 13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 - (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611 : Int) * 1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015) * (54798717542961424430442430415521432551585967250293238238679148966663893165870205237889743303441586165081603222191228404124598921870268809806434237977537105887232 : Int) = (-631200588722207541574659172994897932497060636288322414580559836464936320685016832218393017891400962382317945385104576275655682471449437320346553702994050050643 : Int) * 1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 * 13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) = N3.frac (-631200588722207541574659172994897932497060636288322414580559836464936320685016832218393017891400962382317945385104576275655682471449437320346553702994050050643) (54798717542961424430442430415521432551585967250293238238679148966663893165870205237889743303441586165081603222191228404124598921870268809806434237977537105887232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (54798717542961424430442430415521432551585967250293238238679148966663893165870205237889743303441586165081603222191228404124598921870268809806434237977537105887232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-631200588722207541574659172994897932497060636288322414580559836464936320685016832218393017891400962382317945385104576275655682471449437320346553702994050050643 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 54798717542961424430442430415521432551585967250293238238679148966663893165870205237889743303441586165081603222191228404124598921870268809806434237977537105887232) * (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 : Int) = (17811000811806830168446511466536121827802466163786740345796935636576722812931078744626586666013949007438331834863445076982260712788026512320810299514109059096454565933887870097 : Int) * 54798717542961424430442430415521432551585967250293238238679148966663893165870205237889743303441586165081603222191228404124598921870268809806434237977537105887232 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) + ((q11EdgeS000G027082P06LogK : Rat) * L2.lo)) = N3.frac (17811000811806830168446511466536121827802466163786740345796935636576722812931078744626586666013949007438331834863445076982260712788026512320810299514109059096454565933887870097) (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19806212909139955829076582939988302777514493380435175401893896052034429141875714354109857344202100300404735608683395973684337323039525336 : Int) * 13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 + (200112466924317511795525423852555830137037635458371612256057407202386143439595448684469414296110416249921865200123101254223581232611 : Int) * 1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015) * (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 : Int) = (-3156002943611037707873295856569766051663967686029544271095454316569100914173476446337553986956786787448580882177807480941640929860528848196562515837579838483553 : Int) * 1719508958318451992770550446509846281756646508996705457230539242343520698126017080566663723481633176730990839399771724126501956183736461015 * 13047313700705101054867245337028912512282373154831723390161702134919974563302429818545176977009901467876572195759816286696333076635778288049151009042270739496960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) = N3.frac (-3156002943611037707873295856569766051663967686029544271095454316569100914173476446337553986956786787448580882177807480941640929860528848196562515837579838483553) (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086919532205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3156002943611037707873295856569766051663967686029544271095454316569100914173476446337553986956786787448580882177807480941640929860528848196562515837579838483553 : Int) * 1086919532205 + (1 : Int) * 273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160) * (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 : Int) = (-3156002943358955028708477818390078197594959058927438732986921590448997907340493754635782659886195885170327595752951797702469249434242424518638741812459276463201 : Int) * 273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 * 1086919532205 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) + ((q11EdgeS000G027082P06LogUp - q11EdgeS000G027082P06LogDown) / q11EdgeS000G027082P06LogDown)) = N3.frac (-3156002943358955028708477818390078197594959058927438732986921590448997907340493754635782659886195885170327595752951797702469249434242424518638741812459276463201) (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3156002943358955028708477818390078197594959058927438732986921590448997907340493754635782659886195885170327595752951797702469249434242424518638741812459276463201 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160) * (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 : Int) = (17811000811830870646145677920307638492979101550691626639463184666511334122676675263266103677217730130879142119257688223354218222690404680818250353579037334952381668136292625263 : Int) * 273993587714807122152212152077607162757929836251466191193395744833319465829351026189448716517207930825408016110956142020622994609351344049032171189887685529436160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) + ((q11EdgeS000G027082P06LogUp - q11EdgeS000G027082P06LogDown) / q11EdgeS000G027082P06LogDown)) + ((q11EdgeS000G027082P06LogK : Rat) * L2.hi)) = N3.frac (17811000811830870646145677920307638492979101550691626639463184666511334122676675263266103677217730130879142119257688223354218222690404680818250353579037334952381668136292625263) (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749458628786 : Int) * 26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 ≤ (17811000811806830168446511466536121827802466163786740345796935636576722812931078744626586666013949007438331834863445076982260712788026512320810299514109059096454565933887870097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11928060331414089350176642991082113198758829294146360659239081844414662927755428062667466299183237967507601004713375928786158167290060030788111819706668604396569650614105014272 rfl
  have hInt115 : (17811000811806830168446511466536121827802466163786740345796935636576722812931078744626586666013949007438331834863445076982260712788026512320810299514109059096454565933887870097 : Int) * 1099511627776 < ((749458628786 : Int)+1) * 26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14202004414947368679781333548301504465380902709205441326825423239939686764527346499161978253925733706973601703622132610473084330092232149180929164436367811603430349385894985727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) + ((q11EdgeS000G027082P06LogK : Rat) * L2.lo))) = N3.frac (749458628786) 1099511627776 := root129_rdn_cert (749458628786 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749458628788 : Int)-1) * 26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 < (17811000811830870646145677920307638492979101550691626639463184666511334122676675263266103677217730130879142119257688223354218222690404680818250353579037334952381668136292625263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12230780352575766144912409364372044353254180527963588448760008780300473892926727447949834026501572075742170287340697861798374568053685784729805014603199988557336624785510105087 rfl
  have hInt119 : (17811000811830870646145677920307638492979101550691626639463184666511334122676675263266103677217730130879142119257688223354218222690404680818250353579037334952381668136292625263 : Int) * 1099511627776 ≤ (749458628788 : Int) * 26130064746361458029957976539383617664139732003351801986064505084354349692282774561829444553108971674481202708335508539259242497382292179969040984143036416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13899284393785691885045567175011573310885551475388213537304496304053875799356047113879610526607399598739032420994810677460867929328606395239235969539836427442663375214489894912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) + ((q11EdgeS000G027082P06LogUp - q11EdgeS000G027082P06LogDown) / q11EdgeS000G027082P06LogDown)) + ((q11EdgeS000G027082P06LogK : Rat) * L2.hi))) = N3.frac (749458628788) 1099511627776 := root129_rup_cert (749458628788 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082P06LogPositive.lo = N3.frac (374729314393) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G027082P06LogPositive.hi = N3.frac (187364657197) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749458628786 : Int) * 549755813888 = (374729314393 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) + ((q11EdgeS000G027082P06LogK : Rat) * L2.lo))) = q11EdgeS000G027082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749458628788 : Int) * 274877906944 = (187364657197 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082P06LogY * q11EdgeS000G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082P06LogY) * q11EdgeS000G027082P06LogP6) / ((1 : Rat) - (q11EdgeS000G027082P06LogY ^ 2))))) + ((q11EdgeS000G027082P06LogUp - q11EdgeS000G027082P06LogDown) / q11EdgeS000G027082P06LogDown)) + ((q11EdgeS000G027082P06LogK : Rat) * L2.hi))) = q11EdgeS000G027082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082P06LogValue : QI := ⟨((374729314393 : Rat) / 549755813888), ((187364657197 : Rat) / 274877906944)⟩
theorem q11EdgeS000G027082P06LogValue_exact : logI q11EdgeS000G027082P06LogArgument = q11EdgeS000G027082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P06LogArgument q11EdgeS000G027082P06LogK q11EdgeS000G027082P06LogPositive q11EdgeS000G027082P06LogValue q11EdgeS000G027082P06LogK_exact q11EdgeS000G027082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P06LogArgument = N3.frac (193247575649247694750812774370333267058961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (193247575649247694750812774370333267058961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193247575649247694750812774370333267058960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P06LogPositive.lo = N3.frac (374729314393) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G027082P06LogPositive.hi = N3.frac (187364657197) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G027082P06LogValue.lo = N3.frac (374729314393) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G027082P06LogValue.hi = N3.frac (187364657197) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374729314393 : Int) * 549755813888 = (374729314393 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G027082P06LogPositive.lo = q11EdgeS000G027082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187364657197 : Int) * 274877906944 = (187364657197 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G027082P06LogPositive.hi = q11EdgeS000G027082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P06AtanMagnitude : Rat := ((146446681714321580323 : Rat) / 5032123287500000000)
def q11EdgeS000G027082P06AtanReduced : Rat := ((5032123287500000000 : Rat) / 146446681714321580323)
def q11EdgeS000G027082P06AtanRatio : Rat := ((5032123287500000000 : Rat) / 146446681714321580323)
def q11EdgeS000G027082P06AtanDown : Rat := ((2361302251 : Rat) / 68719476736)
def q11EdgeS000G027082P06AtanUp : Rat := ((37780836017 : Rat) / 1099511627776)
def q11EdgeS000G027082P06AtanIndex : Nat := 0
theorem q11EdgeS000G027082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P06AtanArgument = q11EdgeS000G027082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P06AtanArgument = N3.frac (146446681714321580323) (5032123287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (0 : Int) * 5032123287500000000 ≤ (146446681714321580323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146446681714321580323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P06AtanMagnitude = N3.frac (146446681714321580323) (5032123287500000000) := rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146446681714321580323 : Int) * 5032123287500000000 = (146446681714321580323 : Int) * 5032123287500000000 := rfl
  have hBridge11 : q11EdgeS000G027082P06AtanArgument = q11EdgeS000G027082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P06AtanMagnitude = q11EdgeS000G027082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P06AtanMagnitude = N3.frac (146446681714321580323) (5032123287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (1 : Int) * 5032123287500000000 < (146446681714321580323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141414558426821580322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5032123287500000000 * (146446681714321580323 : Int) = (5032123287500000000 : Int) * 1 * (146446681714321580323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P06AtanMagnitude) = N3.frac (5032123287500000000) (146446681714321580323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P06AtanReduced = N3.frac (5032123287500000000) (146446681714321580323) := rfl
  have hInt14 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5032123287500000000 : Int) * 146446681714321580323 = (5032123287500000000 : Int) * 146446681714321580323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P06AtanMagnitude) = q11EdgeS000G027082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P06AtanIndex_exact : atIdx q11EdgeS000G027082P06AtanReduced = q11EdgeS000G027082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P06AtanReduced = N3.frac (5032123287500000000) (146446681714321580323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (146446681714321580323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146446681714321580322 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5032123287500000000 : Int) * 8 < (1 : Int) * 146446681714321580323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106189695414321580322 rfl
  have hBridge13 : q11EdgeS000G027082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P06AtanIndex]
theorem q11EdgeS000G027082P06AtanRatio_exact : (q11EdgeS000G027082P06AtanReduced - (q11EdgeS000G027082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P06AtanReduced * ((q11EdgeS000G027082P06AtanIndex : Rat) / 4)) = q11EdgeS000G027082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P06AtanReduced = N3.frac (5032123287500000000) (146446681714321580323) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5032123287500000000 : Int) * 1 - (0 : Int) * 146446681714321580323) * (146446681714321580323 : Int) = (5032123287500000000 : Int) * 146446681714321580323 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P06AtanReduced - ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (5032123287500000000) (146446681714321580323) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5032123287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 146446681714321580323 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P06AtanReduced * ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P06AtanReduced * ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5032123287500000000 : Int) * 1 * (146446681714321580323 : Int) = (5032123287500000000 : Int) * 146446681714321580323 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P06AtanReduced - ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P06AtanReduced * ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5032123287500000000) (146446681714321580323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P06AtanRatio = N3.frac (5032123287500000000) (146446681714321580323) := rfl
  have hInt35 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (146446681714321580323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5032123287500000000 : Int) * 146446681714321580323 = (5032123287500000000 : Int) * 146446681714321580323 := rfl
  have hBridge38 : ((q11EdgeS000G027082P06AtanReduced - ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P06AtanReduced * ((q11EdgeS000G027082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P06AtanDown_exact : rdn q11EdgeS000G027082P06AtanRatio = q11EdgeS000G027082P06AtanDown := by
  have hBridge1 : q11EdgeS000G027082P06AtanRatio = N3.frac (5032123287500000000) (146446681714321580323) := rfl
  have hInt2 : 0 < (146446681714321580323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37780836016 : Int) * 146446681714321580323 ≤ (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72512048726764686832 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 < ((37780836016 : Int)+1) * 146446681714321580323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73934632987556893490 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P06AtanRatio) = N3.frac (37780836016) 1099511627776 := root129_rdn_cert (37780836016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37780836016 : Int) * 68719476736 = (2361302251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P06AtanRatio) = q11EdgeS000G027082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P06AtanUp_exact : rup q11EdgeS000G027082P06AtanRatio = q11EdgeS000G027082P06AtanUp := by
  have hBridge1 : q11EdgeS000G027082P06AtanRatio = N3.frac (5032123287500000000) (146446681714321580323) := rfl
  have hInt2 : 0 < (146446681714321580323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37780836017 : Int)-1) * 146446681714321580323 < (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72512048726764686831 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 ≤ (37780836017 : Int) * 146446681714321580323 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73934632987556893491 rfl
  have hBridge5 : (rup q11EdgeS000G027082P06AtanRatio) = N3.frac (37780836017) 1099511627776 := root129_rup_cert (37780836017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P06AtanUp = N3.frac (37780836017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37780836017 : Int) * 1099511627776 = (37780836017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P06AtanRatio) = q11EdgeS000G027082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P06AtanH0 : Rat := ((105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329 : Rat) / (45 * 2 ^ 360))
def q11EdgeS000G027082P06AtanH1 : Rat := ((7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591 : Rat) / (45 * 2 ^ 288))
def q11EdgeS000G027082P06AtanH2 : Rat := ((947012008315916439484197780434988057905330685404713173893817845249 : Rat) / (45 * 2 ^ 216))
def q11EdgeS000G027082P06AtanH3 : Rat := ((200522569752879707523867733238199019218798605 : Rat) / (63 * 2 ^ 144))
def q11EdgeS000G027082P06AtanH4 : Rat := ((4717804506970990758877 : Rat) / (9 * 2 ^ 72))
def q11EdgeS000G027082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P06AtanP1 : Rat := ((5575748320577667001 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G027082P06AtanP2 : Rat := ((31088969334424674021024075804044334001 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G027082P06AtanP3 : Rat := ((173344268554908966018870702846080433330113582413400001001 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G027082P06AtanP4 : Rat := ((966524014276797758789308275919384143045110261077283757211439189111644668001 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G027082P06AtanP5 : Rat := ((5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G027082P06AtanP6 : Rat := ((30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G027082P06AtanH6_exact : hsum (-q11EdgeS000G027082P06AtanDown ^ 2) 6 0 = q11EdgeS000G027082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge8 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (-5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P06AtanH5_exact : hsum (-q11EdgeS000G027082P06AtanDown ^ 2) 5 1 = q11EdgeS000G027082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge8 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (-5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5575748320577667001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH6)) = q11EdgeS000G027082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P06AtanDown ^ 2) 5 0 q11EdgeS000G027082P06AtanH6 q11EdgeS000G027082P06AtanH5 q11EdgeS000G027082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e58846bf5795e7d9 : q11EdgeS000G027082P06AtanH4 = N3.frac (4717804506970990758877) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanH4_exact : hsum (-q11EdgeS000G027082P06AtanDown ^ 2) 4 2 = q11EdgeS000G027082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge8 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (-5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P06AtanH4 = N3.frac (4717804506970990758877) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e58846bf5795e7d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5575748320577667001 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-506886210961606091 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH5) = N3.frac (-506886210961606091) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-506886210961606091 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4717804506970990758877 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH5)) = N3.frac (4717804506970990758877) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4717804506970990758877 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4717804506970990758877 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH5)) = q11EdgeS000G027082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P06AtanDown ^ 2) 4 1 q11EdgeS000G027082P06AtanH5 q11EdgeS000G027082P06AtanH4 q11EdgeS000G027082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa0de00b998772d7 : q11EdgeS000G027082P06AtanH3 = N3.frac (200522569752879707523867733238199019218798605) (((63 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanH3_exact : hsum (-q11EdgeS000G027082P06AtanDown ^ 2) 3 3 = q11EdgeS000G027082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge8 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (-5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P06AtanH3 = N3.frac (200522569752879707523867733238199019218798605) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fa0de00b998772d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P06AtanH4 = N3.frac (4717804506970990758877) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e58846bf5795e7d9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5575748320577667001 : Int) * (4717804506970990758877 : Int) * (((9 * 2 ^ 144 : Nat) : Int) : Int) = (-26305290556557249993390173662319190717877 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH4) = N3.frac (-26305290556557249993390173662319190717877) (((9 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 144 : Nat) : Int) + (-26305290556557249993390173662319190717877 : Int) * 7) * (((63 * 2 ^ 144 : Nat) : Int) : Int) = (200522569752879707523867733238199019218798605 : Int) * 7 * ((9 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH4)) = N3.frac (200522569752879707523867733238199019218798605) (((63 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (200522569752879707523867733238199019218798605 : Int) * ((63 * 2 ^ 144 : Nat) : Int) = (200522569752879707523867733238199019218798605 : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH4)) = q11EdgeS000G027082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P06AtanDown ^ 2) 3 2 q11EdgeS000G027082P06AtanH4 q11EdgeS000G027082P06AtanH3 q11EdgeS000G027082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_24d6a32cc7f42abf : q11EdgeS000G027082P06AtanH2 = N3.frac (947012008315916439484197780434988057905330685404713173893817845249) (((45 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanH2_exact : hsum (-q11EdgeS000G027082P06AtanDown ^ 2) 2 4 = q11EdgeS000G027082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge8 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (-5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P06AtanH2 = N3.frac (947012008315916439484197780434988057905330685404713173893817845249) (((45 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_24d6a32cc7f42abf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P06AtanH3 = N3.frac (200522569752879707523867733238199019218798605) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fa0de00b998772d7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5575748320577667001 : Int) * (200522569752879707523867733238199019218798605 : Int) * (((9 * 2 ^ 216 : Nat) : Int) : Int) = (-159723340219648159412893743609166592945034640045765478996190515 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH3) = N3.frac (-159723340219648159412893743609166592945034640045765478996190515) (((9 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 216 : Nat) : Int) + (-159723340219648159412893743609166592945034640045765478996190515 : Int) * 5) * (((45 * 2 ^ 216 : Nat) : Int) : Int) = (947012008315916439484197780434988057905330685404713173893817845249 : Int) * 5 * ((9 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH3)) = N3.frac (947012008315916439484197780434988057905330685404713173893817845249) (((45 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (947012008315916439484197780434988057905330685404713173893817845249 : Int) * ((45 * 2 ^ 216 : Nat) : Int) = (947012008315916439484197780434988057905330685404713173893817845249 : Int) * ((45 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH3)) = q11EdgeS000G027082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P06AtanDown ^ 2) 2 3 q11EdgeS000G027082P06AtanH3 q11EdgeS000G027082P06AtanH2 q11EdgeS000G027082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_078c3408c89d20d0 : q11EdgeS000G027082P06AtanH1 = N3.frac (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591) (((45 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanH1_exact : hsum (-q11EdgeS000G027082P06AtanDown ^ 2) 1 5 = q11EdgeS000G027082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge8 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (-5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P06AtanH1 = N3.frac (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591) (((45 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_078c3408c89d20d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P06AtanH2 = N3.frac (947012008315916439484197780434988057905330685404713173893817845249) (((45 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_24d6a32cc7f42abf
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-5575748320577667001 : Int) * (947012008315916439484197780434988057905330685404713173893817845249 : Int) * (((45 * 2 ^ 288 : Nat) : Int) : Int) = (-5280300614934354703469239950971548051800446315070764718371337839461564978785271928249 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((45 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH2) = N3.frac (-5280300614934354703469239950971548051800446315070764718371337839461564978785271928249) (((45 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 288 : Nat) : Int) + (-5280300614934354703469239950971548051800446315070764718371337839461564978785271928249 : Int) * 3) * (((45 * 2 ^ 288 : Nat) : Int) : Int) = (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591 : Int) * 3 * ((45 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH2)) = N3.frac (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591) (((45 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591 : Int) * ((45 * 2 ^ 288 : Nat) : Int) = (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591 : Int) * ((45 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH2)) = q11EdgeS000G027082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P06AtanDown ^ 2) 1 4 q11EdgeS000G027082P06AtanH2 q11EdgeS000G027082P06AtanH1 q11EdgeS000G027082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5aa995d2e7b58cb6 : q11EdgeS000G027082P06AtanH0 = N3.frac (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329) (((45 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanH0_exact : hsum (-q11EdgeS000G027082P06AtanDown ^ 2) 0 6 = q11EdgeS000G027082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge8 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (-5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P06AtanH0 = N3.frac (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329) (((45 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_5aa995d2e7b58cb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P06AtanH1 = N3.frac (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591) (((45 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_078c3408c89d20d0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-5575748320577667001 : Int) * (7454568245531865277627264482251341053455041815645144996888588315557930890209215361067591 : Int) * (((45 * 2 ^ 360 : Nat) : Int) : Int) = (-41564796375655903410342777787971558965844929513690721626531277318206548167132128577103231624888167451264591 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((45 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH1) = N3.frac (-41564796375655903410342777787971558965844929513690721626531277318206548167132128577103231624888167451264591) (((45 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 360 : Nat) : Int) + (-41564796375655903410342777787971558965844929513690721626531277318206548167132128577103231624888167451264591 : Int) * 1) * (((45 * 2 ^ 360 : Nat) : Int) : Int) = (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329 : Int) * 1 * ((45 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH1)) = N3.frac (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329) (((45 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329 : Int) * ((45 * 2 ^ 360 : Nat) : Int) = (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329 : Int) * ((45 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P06AtanDown ^ 2)) * q11EdgeS000G027082P06AtanH1)) = q11EdgeS000G027082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P06AtanDown ^ 2) 0 5 q11EdgeS000G027082P06AtanH1 q11EdgeS000G027082P06AtanH0 q11EdgeS000G027082P06AtanH1_exact hBridge33
theorem q11EdgeS000G027082P06AtanP0_exact : (q11EdgeS000G027082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a569fedf8e5011f : q11EdgeS000G027082P06AtanP1 = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanP1_exact : (q11EdgeS000G027082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P06AtanP1 = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3a569fedf8e5011f
  have hBridge2 : q11EdgeS000G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge10 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5575748320577667001 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06AtanP0 * (q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5575748320577667001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (5575748320577667001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P06AtanP0 * (q11EdgeS000G027082P06AtanDown ^ 2)) = q11EdgeS000G027082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06AtanDown ^ 2) 0 q11EdgeS000G027082P06AtanP0 q11EdgeS000G027082P06AtanP1 q11EdgeS000G027082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f712148bb6c21e28 : q11EdgeS000G027082P06AtanP2 = N3.frac (31088969334424674021024075804044334001) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanP2_exact : (q11EdgeS000G027082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P06AtanP2 = N3.frac (31088969334424674021024075804044334001) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f712148bb6c21e28
  have hBridge2 : q11EdgeS000G027082P06AtanP1 = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3a569fedf8e5011f
  have hBridge3 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge10 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5575748320577667001 : Int) * (5575748320577667001 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (31088969334424674021024075804044334001 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06AtanP1 * (q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (31088969334424674021024075804044334001) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31088969334424674021024075804044334001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (31088969334424674021024075804044334001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P06AtanP1 * (q11EdgeS000G027082P06AtanDown ^ 2)) = q11EdgeS000G027082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06AtanDown ^ 2) 1 q11EdgeS000G027082P06AtanP1 q11EdgeS000G027082P06AtanP2 q11EdgeS000G027082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d33d5181a7f27dcd : q11EdgeS000G027082P06AtanP3 = N3.frac (173344268554908966018870702846080433330113582413400001001) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanP3_exact : (q11EdgeS000G027082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P06AtanP3 = N3.frac (173344268554908966018870702846080433330113582413400001001) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d33d5181a7f27dcd
  have hBridge2 : q11EdgeS000G027082P06AtanP2 = N3.frac (31088969334424674021024075804044334001) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f712148bb6c21e28
  have hBridge3 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge10 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31088969334424674021024075804044334001 : Int) * (5575748320577667001 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (173344268554908966018870702846080433330113582413400001001 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06AtanP2 * (q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (173344268554908966018870702846080433330113582413400001001) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173344268554908966018870702846080433330113582413400001001 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (173344268554908966018870702846080433330113582413400001001 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P06AtanP2 * (q11EdgeS000G027082P06AtanDown ^ 2)) = q11EdgeS000G027082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06AtanDown ^ 2) 2 q11EdgeS000G027082P06AtanP2 q11EdgeS000G027082P06AtanP3 q11EdgeS000G027082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b2fa6fc1d4bcd5f : q11EdgeS000G027082P06AtanP4 = N3.frac (966524014276797758789308275919384143045110261077283757211439189111644668001) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanP4_exact : (q11EdgeS000G027082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P06AtanP4 = N3.frac (966524014276797758789308275919384143045110261077283757211439189111644668001) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b2fa6fc1d4bcd5f
  have hBridge2 : q11EdgeS000G027082P06AtanP3 = N3.frac (173344268554908966018870702846080433330113582413400001001) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d33d5181a7f27dcd
  have hBridge3 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge10 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173344268554908966018870702846080433330113582413400001001 : Int) * (5575748320577667001 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (966524014276797758789308275919384143045110261077283757211439189111644668001 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06AtanP3 * (q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (966524014276797758789308275919384143045110261077283757211439189111644668001) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (966524014276797758789308275919384143045110261077283757211439189111644668001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (966524014276797758789308275919384143045110261077283757211439189111644668001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P06AtanP3 * (q11EdgeS000G027082P06AtanDown ^ 2)) = q11EdgeS000G027082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06AtanDown ^ 2) 3 q11EdgeS000G027082P06AtanP3 q11EdgeS000G027082P06AtanP4 q11EdgeS000G027082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2ef8cb39c8bdfd5a : q11EdgeS000G027082P06AtanP5 = N3.frac (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanP5_exact : (q11EdgeS000G027082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P06AtanP5 = N3.frac (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2ef8cb39c8bdfd5a
  have hBridge2 : q11EdgeS000G027082P06AtanP4 = N3.frac (966524014276797758789308275919384143045110261077283757211439189111644668001) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1b2fa6fc1d4bcd5f
  have hBridge3 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge10 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (966524014276797758789308275919384143045110261077283757211439189111644668001 : Int) * (5575748320577667001 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06AtanP4 * (q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P06AtanP4 * (q11EdgeS000G027082P06AtanDown ^ 2)) = q11EdgeS000G027082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06AtanDown ^ 2) 4 q11EdgeS000G027082P06AtanP4 q11EdgeS000G027082P06AtanP5 q11EdgeS000G027082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be1d690117719eb0 : q11EdgeS000G027082P06AtanP6 = N3.frac (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanP6_exact : (q11EdgeS000G027082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P06AtanP6 = N3.frac (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_be1d690117719eb0
  have hBridge2 : q11EdgeS000G027082P06AtanP5 = N3.frac (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2ef8cb39c8bdfd5a
  have hBridge3 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2361302251 : Int) * (2361302251 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (5575748320577667001 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P06AtanDown ^ 2) = (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanDown) := pow_two q11EdgeS000G027082P06AtanDown
  have hBridge10 : (q11EdgeS000G027082P06AtanDown ^ 2) = N3.frac (5575748320577667001) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5389094649401840147271009798622943693633244378096250151665811480725759249311529137861778335001 : Int) * (5575748320577667001 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P06AtanP5 * (q11EdgeS000G027082P06AtanDown ^ 2)) = N3.frac (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P06AtanP5 * (q11EdgeS000G027082P06AtanDown ^ 2)) = q11EdgeS000G027082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P06AtanDown ^ 2) 5 q11EdgeS000G027082P06AtanP5 q11EdgeS000G027082P06AtanP6 q11EdgeS000G027082P06AtanP5_exact hBridge19
def q11EdgeS000G027082P06AtanSeries : QI := ⟨((15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Rat) / (585 * 2 ^ 468)), ((15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Rat) / (585 * 2 ^ 468))⟩
def q11EdgeS000G027082P06AtanShifted : QI := ⟨((15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Rat) / (585 * 2 ^ 468)), ((15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Rat) / (585 * 2 ^ 468))⟩
def q11EdgeS000G027082P06AtanPositive : QI := ⟨((13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221 : Rat) / (11157989501953125 * 2 ^ 468)), ((13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347 : Rat) / (11157989501953125 * 2 ^ 468))⟩
def q11EdgeS000G027082P06AtanValue : QI := ⟨((211167856131 : Rat) / 137438953472), ((844671424525 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5913a3be142f6f01 : q11EdgeS000G027082P06AtanSeries.lo = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_392f6dee50d9f60d : q11EdgeS000G027082P06AtanSeries.hi = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanSeries_exact : atser q11EdgeS000G027082P06AtanRatio = q11EdgeS000G027082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P06AtanRatio q11EdgeS000G027082P06AtanDown q11EdgeS000G027082P06AtanUp q11EdgeS000G027082P06AtanH0 q11EdgeS000G027082P06AtanP6 q11EdgeS000G027082P06AtanSeries
    q11EdgeS000G027082P06AtanDown_exact q11EdgeS000G027082P06AtanUp_exact q11EdgeS000G027082P06AtanH0_exact q11EdgeS000G027082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P06AtanDown = N3.frac (2361302251) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G027082P06AtanUp = N3.frac (37780836017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082P06AtanH0 = N3.frac (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329) (((45 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_5aa995d2e7b58cb6
  have hBridge7 : q11EdgeS000G027082P06AtanP6 = N3.frac (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_be1d690117719eb0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (2361302251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2361302251 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (2361302251 : Int) * (105642851428446839351616284077732194672939869771360703460201562441631199581990247827289351695689703468985809329 : Int) * (((45 * 2 ^ 396 : Nat) : Int) : Int) = (249454702880050087194806912081004490256383123278760884413517438307140807684783831254626205387362763798838700255624499579 : Int) * 68719476736 * ((45 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanH0) = N3.frac (249454702880050087194806912081004490256383123278760884413517438307140807684783831254626205387362763798838700255624499579) (((45 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2361302251 : Int) * (30048235440836401350279992911130859177842286850612590655245364479551948987375438396061661295386951991626801002001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (70952965985024971831155586741317340732203001263339211043172444102881460615326793266732230351596785653857298357954016804251 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanP6) = N3.frac (70952965985024971831155586741317340732203001263339211043172444102881460615326793266732230351596785653857298357954016804251) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (70952965985024971831155586741317340732203001263339211043172444102881460615326793266732230351596785653857298357954016804251 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (70952965985024971831155586741317340732203001263339211043172444102881460615326793266732230351596785653857298357954016804251 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanP6) / (13 : Rat)) = N3.frac (70952965985024971831155586741317340732203001263339211043172444102881460615326793266732230351596785653857298357954016804251) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((249454702880050087194806912081004490256383123278760884413517438307140807684783831254626205387362763798838700255624499579 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (70952965985024971831155586741317340732203001263339211043172444102881460615326793266732230351596785653857298357954016804251 : Int) * ((45 * 2 ^ 396 : Nat) : Int)) * (((585 * 2 ^ 468 : Nat) : Int) : Int) = (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * ((45 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanH0) - ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanP6) / (13 : Rat))) = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((249454702880050087194806912081004490256383123278760884413517438307140807684783831254626205387362763798838700255624499579 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (70952965985024971831155586741317340732203001263339211043172444102881460615326793266732230351596785653857298357954016804251 : Int) * ((45 * 2 ^ 396 : Nat) : Int)) * (((585 * 2 ^ 468 : Nat) : Int) : Int) = (15314214862374408329558733309816704663314971068234028856494534755394575193467432938714092485778327477048726461135018253817870621031993477633087 : Int) * ((45 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanH0) + ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanP6) / (13 : Rat))) = N3.frac (15314214862374408329558733309816704663314971068234028856494534755394575193467432938714092485778327477048726461135018253817870621031993477633087) (((585 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37780836017 : Int) * 68719476736 - (2361302251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G027082P06AtanUp - q11EdgeS000G027082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((15314214862374408329558733309816704663314971068234028856494534755394575193467432938714092485778327477048726461135018253817870621031993477633087 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 468 : Nat) : Int)) * (((585 * 2 ^ 468 : Nat) : Int) : Int) = (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * ((585 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanH0) + ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P06AtanUp - q11EdgeS000G027082P06AtanDown)) = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P06AtanSeries.lo = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5913a3be142f6f01
  have hBridge52 : q11EdgeS000G027082P06AtanSeries.hi = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_392f6dee50d9f60d
  have hInt53 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * ((585 * 2 ^ 468 : Nat) : Int) = (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanH0) - ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanP6) / (13 : Rat))) = q11EdgeS000G027082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * ((585 * 2 ^ 468 : Nat) : Int) = (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanH0) + ((q11EdgeS000G027082P06AtanDown * q11EdgeS000G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P06AtanUp - q11EdgeS000G027082P06AtanDown)) = q11EdgeS000G027082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3811f288b96ff504 : q11EdgeS000G027082P06AtanShifted.lo = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d43af2bc67845746 : q11EdgeS000G027082P06AtanShifted.hi = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanShifted_exact : atanS q11EdgeS000G027082P06AtanReduced = q11EdgeS000G027082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P06AtanReduced q11EdgeS000G027082P06AtanRatio q11EdgeS000G027082P06AtanIndex q11EdgeS000G027082P06AtanSeries q11EdgeS000G027082P06AtanShifted
    q11EdgeS000G027082P06AtanIndex_exact q11EdgeS000G027082P06AtanRatio_exact q11EdgeS000G027082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P06AtanSeries.lo = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5913a3be142f6f01
  have hBridge5 : q11EdgeS000G027082P06AtanSeries.hi = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_392f6dee50d9f60d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 468 : Nat) : Int) + (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * 1) * (((585 * 2 ^ 468 : Nat) : Int) : Int) = (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * 1 * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P06AtanSeries.lo) = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 468 : Nat) : Int) + (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * 1) * (((585 * 2 ^ 468 : Nat) : Int) : Int) = (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * 1 * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P06AtanSeries.hi) = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P06AtanShifted.lo = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3811f288b96ff504
  have hBridge17 : q11EdgeS000G027082P06AtanShifted.hi = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d43af2bc67845746
  have hInt18 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * ((585 * 2 ^ 468 : Nat) : Int) = (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P06AtanSeries.lo) = q11EdgeS000G027082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * ((585 * 2 ^ 468 : Nat) : Int) = (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P06AtanSeries.hi) = q11EdgeS000G027082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_80c58ce615991fa2 : q11EdgeS000G027082P06AtanPositive.lo = N3.frac (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecffa6eab696d606 : q11EdgeS000G027082P06AtanPositive.hi = N3.frac (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P06AtanPositive_exact : atanP q11EdgeS000G027082P06AtanMagnitude = q11EdgeS000G027082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P06AtanMagnitude q11EdgeS000G027082P06AtanReduced q11EdgeS000G027082P06AtanShifted q11EdgeS000G027082P06AtanPositive
    q11EdgeS000G027082P06AtanReduced_exact q11EdgeS000G027082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P06AtanMagnitude = N3.frac (146446681714321580323) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (1 : Int) * 5032123287500000000 < (146446681714321580323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141414558426821580322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P06AtanShifted.lo = N3.frac (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3811f288b96ff504
  have hBridge24 : q11EdgeS000G027082P06AtanShifted.hi = N3.frac (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847) (((585 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d43af2bc67845746
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 468 : Nat) : Int) - (15314214862779911272323902483030047737745897059861607778768247929513257832132321304980665233147923733941456874431761718420975893411980948214847 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) = (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221 : Int) * 100000000000000000000 * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P06AtanShifted.hi) = N3.frac (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 468 : Nat) : Int) - (15314214862374408323172966371164457198510968261515468190596264641694046199581912969454761030398916083042825729491307544970713768816131965250497 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) = (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347 : Int) * 200000000000000000000 * ((585 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P06AtanShifted.lo) = N3.frac (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P06AtanPositive.lo = N3.frac (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_80c58ce615991fa2
  have hBridge46 : q11EdgeS000G027082P06AtanPositive.hi = N3.frac (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ecffa6eab696d606
  have hInt47 : (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221 : Int) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) = (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221 : Int) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P06AtanShifted.hi) = q11EdgeS000G027082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347 : Int) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) = (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347 : Int) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P06AtanShifted.lo) = q11EdgeS000G027082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P06AtanValue_exact : atanI q11EdgeS000G027082P06AtanArgument = q11EdgeS000G027082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P06AtanArgument q11EdgeS000G027082P06AtanMagnitude q11EdgeS000G027082P06AtanPositive q11EdgeS000G027082P06AtanValue
    q11EdgeS000G027082P06AtanMagnitude_exact q11EdgeS000G027082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P06AtanArgument = N3.frac (146446681714321580323) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (0 : Int) * 5032123287500000000 ≤ (146446681714321580323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146446681714321580323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P06AtanPositive.lo = N3.frac (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_80c58ce615991fa2
  have hBridge10 : q11EdgeS000G027082P06AtanPositive.hi = N3.frac (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347) (((11157989501953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ecffa6eab696d606
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1689342849048 : Int) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) ≤ (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3545049203781061757078768875933296657717209744499694677275060294885477296587085199511458041258803041890732327167856109415495436410963065989971681897397354496 rfl
  have hInt13 : (13065977032249984958929704966239903096145693252462845459713215258861349913278645954954226696221018218054146436365985183754139850256839441068515769689465716221 : Int) * 1099511627776 < ((1689342849048 : Int)+1) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4958963870477538862348319676356356394220394175541926628018375035528002374339670503404977252092230675170189175625458172406859402643828409210028318102602645503 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P06AtanPositive.lo) = N3.frac (1689342849048) 1099511627776 := root129_rdn_cert (1689342849048 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1689342849050 : Int)-1) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) < (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3545049384451607115895449286190537712254097715489590116698586056002271669658107163194701605803134553050300092059751099271665045054925786562993042644399030271 rfl
  have hInt17 : (13065977032257719313928869778617909785980555456057006653519274419662943739725279306218833466118563672039054676846039420283976129763982453345325259644017017347 : Int) * 1099511627776 ≤ (1689342849050 : Int) * ((11157989501953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4958963689806993503531639266099115339683506204552031188594849274411208001268648539721733687547899164010621410733563182550689793999865688637006957355600969728 rfl
  have hBridge18 : (rup q11EdgeS000G027082P06AtanPositive.hi) = N3.frac (1689342849050) 1099511627776 := root129_rup_cert (1689342849050 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P06AtanValue.lo = N3.frac (211167856131) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G027082P06AtanValue.hi = N3.frac (844671424525) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689342849048 : Int) * 137438953472 = (211167856131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P06AtanPositive.lo) = q11EdgeS000G027082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689342849050 : Int) * 549755813888 = (844671424525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P06AtanPositive.hi) = q11EdgeS000G027082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P06 : EV := ⟨⟨((-936936489169 : Rat) / 1099511627776), ((-936936489167 : Rat) / 1099511627776)⟩, ⟨((374729314393 : Rat) / 1099511627776), ((187364657197 : Rat) / 549755813888)⟩, ⟨((211167856131 : Rat) / 137438953472), ((844671424525 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G027082P06AtU_exact : edge q11EdgeS000G027082P06U q11EdgeS000G027082Y = q11EdgeS000G027082P06 := by
  refine q11Edge082_exact q11EdgeS000G027082P06U q11EdgeS000G027082Y q11EdgeS000G027082P06LogArgument q11EdgeS000G027082P06AtanArgument q11EdgeS000G027082P06LogValue q11EdgeS000G027082P06AtanValue q11EdgeS000G027082P06
    q11EdgeS000G027082P06LogArgument_exact q11EdgeS000G027082P06AtanArgument_exact q11EdgeS000G027082P06LogValue_exact q11EdgeS000G027082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P06U = N3.frac (439340045142964740969) (312639066994466405000) := rfl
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
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (439340045142964740969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439340045142964740969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P06LogValue.lo = N3.frac (374729314393) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G027082P06LogValue.hi = N3.frac (187364657197) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374729314393 : Int) * (1099511627776 : Int) = (374729314393 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.lo) = N3.frac (374729314393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (187364657197 : Int) * (549755813888 : Int) = (187364657197 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.hi) = N3.frac (187364657197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P06AtanValue.lo = N3.frac (211167856131) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G027082P06AtanValue.hi = N3.frac (844671424525) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374729314393 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724782313383 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724782313383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (439340045142964740969 : Int) * (-724782313383 : Int) * (343750289457455672946096865280000 : Int) = (-318425894280509637926713177088127 : Int) * 312639066994466405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.lo) - (1 : Rat))) = N3.frac (-318425894280509637926713177088127) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268554913638637244489138176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (211167856131 : Int) * (268554913638637244489138176 : Int) = (19924175370154776574921875 : Int) * 62527813398893281 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.lo) = N3.frac (19924175370154776574921875) (268554913638637244489138176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268554913638637244489138176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-318425894280509637926713177088127 : Int) * 268554913638637244489138176 + (19924175370154776574921875 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-292922949806711523910813177088127 : Int) * 343750289457455672946096865280000 * 268554913638637244489138176 := rfl
  have hBridge57 : ((q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.lo)) = N3.frac (-292922949806711523910813177088127) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((187364657197 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362391156691 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.hi) - (1 : Rat)) = N3.frac (-362391156691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (439340045142964740969 : Int) * (-362391156691 : Int) * (171875144728727836473048432640000 : Int) = (-159212947140035148940785106173579 : Int) * 312639066994466405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159212947140035148940785106173579) (171875144728727836473048432640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (844671424525 : Int) * (1074219654554548977956552704 : Int) = (79696701480713458611328125 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.hi) = N3.frac (79696701480713458611328125) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171875144728727836473048432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159212947140035148940785106173579 : Int) * 1074219654554548977956552704 + (79696701480713458611328125 : Int) * 171875144728727836473048432640000) * (171875144728727836473048432640000 : Int) = (-146461474903120995562972606173579 : Int) * 171875144728727836473048432640000 * 1074219654554548977956552704 := rfl
  have hBridge77 : ((q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.hi)) = N3.frac (-146461474903120995562972606173579) (171875144728727836473048432640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-936936489169 : Int) * 343750289457455672946096865280000 ≤ (-292922949806711523910813177088127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171099776722550149242906579304448 rfl
  have hInt80 : (-292922949806711523910813177088127 : Int) * 1099511627776 < ((-936936489169 : Int)+1) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172650512734905523703190285975551 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.lo))) = N3.frac (-936936489169) 1099511627776 := root129_rdn_cert (-936936489169 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171875144728727836473048432640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-936936489167 : Int)-1) * 171875144728727836473048432640000 < (-146461474903120995562972606173579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171803121924734404937904549789695 rfl
  have hInt84 : (-146461474903120995562972606173579 : Int) * 1099511627776 ≤ (-936936489167 : Int) * 171875144728727836473048432640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72022803993431535143882850304 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.hi))) = N3.frac (-936936489167) 1099511627776 := root129_rup_cert (-936936489167 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P06.g.lo = N3.frac (-936936489169) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-936936489169 : Int) * 1099511627776 = (-936936489169 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.lo))) = q11EdgeS000G027082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P06.g.hi = N3.frac (-936936489167) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-936936489167 : Int) * 1099511627776 = (-936936489167 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P06AtanValue.hi))) = q11EdgeS000G027082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P06.l.lo = N3.frac (374729314393) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374729314393 : Int) * 1099511627776 = (374729314393 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.lo) = q11EdgeS000G027082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P06.l.hi = N3.frac (187364657197) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (187364657197 : Int) * 549755813888 = (187364657197 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P06LogValue.hi) = q11EdgeS000G027082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P06.a.lo = N3.frac (211167856131) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (211167856131 : Int) * 137438953472 = (211167856131 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G027082P06AtanValue.lo = q11EdgeS000G027082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P06.a.hi = N3.frac (844671424525) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844671424525 : Int) * 549755813888 = (844671424525 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G027082P06AtanValue.hi = q11EdgeS000G027082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P06_exact : edge (q11EdgeS000G027082X - pinnedEdge 6) q11EdgeS000G027082Y = q11EdgeS000G027082P06 := by
  rw [q11EdgeS000G027082P06U_exact]
  exact q11EdgeS000G027082P06AtU_exact

end Li2Lean.P0.Q11Data
end
