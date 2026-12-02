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
def q11EdgeS000G027082P05U : Rat := ((239209964258636520797 : Rat) / 156319533497233202500)
def q11EdgeS000G027082P05LogArgument : Rat := ((57278382096374511291990655005977013515209 : Rat) / 24435796552792613261029722668406006250000)
def q11EdgeS000G027082P05AtanArgument : Rat := ((239209964258636520797 : Rat) / 7548184931250000000)
theorem q11EdgeS000G027082P05U_exact : q11EdgeS000G027082X - pinnedEdge 5 = q11EdgeS000G027082P05U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (28 : Int) * 312639066994466405000) * (156319533497233202500 : Int) = (239209964258636520797 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 5) = N3.frac (239209964258636520797) (156319533497233202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P05U = N3.frac (239209964258636520797) (156319533497233202500) := rfl
  have hInt9 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (239209964258636520797 : Int) * 156319533497233202500 = (239209964258636520797 : Int) * 156319533497233202500 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 5) = q11EdgeS000G027082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P05LogArgument_exact : q11EdgeS000G027082P05U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P05LogArgument := by
  have hBridge1 : q11EdgeS000G027082P05U = N3.frac (239209964258636520797) (156319533497233202500) := rfl
  have hInt2 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239209964258636520797 : Int) * (239209964258636520797 : Int) * (24435796552792613261029722668406006250000 : Int) = (57221407000618161724764092505977013515209 : Int) * 156319533497233202500 * 156319533497233202500 := rfl
  have hBridge6 : (q11EdgeS000G027082P05U * q11EdgeS000G027082P05U) = N3.frac (57221407000618161724764092505977013515209) (24435796552792613261029722668406006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05U ^ 2) = (q11EdgeS000G027082P05U * q11EdgeS000G027082P05U) := pow_two q11EdgeS000G027082P05U
  have hBridge8 : (q11EdgeS000G027082P05U ^ 2) = N3.frac (57221407000618161724764092505977013515209) (24435796552792613261029722668406006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57221407000618161724764092505977013515209 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 24435796552792613261029722668406006250000) * (24435796552792613261029722668406006250000 : Int) = (57278382096374511291990655005977013515209 : Int) * 24435796552792613261029722668406006250000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P05U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (57278382096374511291990655005977013515209) (24435796552792613261029722668406006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P05LogArgument = N3.frac (57278382096374511291990655005977013515209) (24435796552792613261029722668406006250000) := rfl
  have hInt23 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57278382096374511291990655005977013515209 : Int) * 24435796552792613261029722668406006250000 = (57278382096374511291990655005977013515209 : Int) * 24435796552792613261029722668406006250000 := rfl
  have hBridge26 : ((q11EdgeS000G027082P05U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P05AtanArgument_exact : q11EdgeS000G027082P05U / q11EdgeS000G027082Y = q11EdgeS000G027082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P05U = N3.frac (239209964258636520797) (156319533497233202500) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (239209964258636520797 : Int) * 62527813398893281 * (7548184931250000000 : Int) = (239209964258636520797 : Int) * 156319533497233202500 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P05U / q11EdgeS000G027082Y) = N3.frac (239209964258636520797) (7548184931250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P05AtanArgument = N3.frac (239209964258636520797) (7548184931250000000) := rfl
  have hInt10 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239209964258636520797 : Int) * 7548184931250000000 = (239209964258636520797 : Int) * 7548184931250000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P05U / q11EdgeS000G027082Y) = q11EdgeS000G027082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P05LogK : Int := 1
def q11EdgeS000G027082P05LogDown : Rat := ((1288647312951 : Rat) / 1099511627776)
def q11EdgeS000G027082P05LogUp : Rat := ((161080914119 : Rat) / 137438953472)
def q11EdgeS000G027082P05LogY : Rat := ((189135685175 : Rat) / 2388158940727)
theorem q11EdgeS000G027082P05LogK_exact : logRed q11EdgeS000G027082P05LogArgument = q11EdgeS000G027082P05LogK := by
  have hBridge1 : q11EdgeS000G027082P05LogArgument = N3.frac (57278382096374511291990655005977013515209) (24435796552792613261029722668406006250000) := rfl
  have hInt2 : (24435796552792613261029722668406006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-995543893637405919348012508744123280311 : Int) * 57278382096374511291990655005977013515209 + (2333590534291747738611393917392971382427 : Int) * 24435796552792613261029722668406006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P05LogArgument.num = (57278382096374511291990655005977013515209 : Int) ∧ q11EdgeS000G027082P05LogArgument.den = (24435796552792613261029722668406006250000 : Nat) := N3.canonical hInt2 (-995543893637405919348012508744123280311) (2333590534291747738611393917392971382427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57278382096374511291990655005977013515209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57278382096374511291990655005977013515209 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57278382096374511291990655005977013515209 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24435796552792613261029722668406006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24435796552792613261029722668406006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24435796552792613261029722668406006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48871593105585226522059445336812012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57278382096374511291990655005977013515209 : Int) * 1 * (48871593105585226522059445336812012500000 : Int) = (57278382096374511291990655005977013515209 : Int) * 24435796552792613261029722668406006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P05LogArgument / pow2z (1 : Int)) = N3.frac (57278382096374511291990655005977013515209) (48871593105585226522059445336812012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48871593105585226522059445336812012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48871593105585226522059445336812012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57278382096374511291990655005977013515209 : Int) * 3 ≤ (4 : Int) * 48871593105585226522059445336812012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23651226133217372212265816329317009454373 rfl
  have hBridge42 : (q11EdgeS000G027082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48871593105585226522059445336812012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48871593105585226522059445336812012499999 rfl
  have hInt45 : (2 : Int) * 48871593105585226522059445336812012500000 ≤ (57278382096374511291990655005977013515209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74091960077953080831853074344307015545627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57278382096374511291990655005977013515209 : Int) - (Nat.log2 24435796552792613261029722668406006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G027082P05LogDown_exact : rdn (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK) = q11EdgeS000G027082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogArgument = N3.frac (57278382096374511291990655005977013515209) (24435796552792613261029722668406006250000) := rfl
  have hInt10 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48871593105585226522059445336812012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57278382096374511291990655005977013515209 : Int) * 1 * (48871593105585226522059445336812012500000 : Int) = (57278382096374511291990655005977013515209 : Int) * 24435796552792613261029722668406006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK) = N3.frac (57278382096374511291990655005977013515209) (48871593105585226522059445336812012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48871593105585226522059445336812012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288647312951 : Int) * 48871593105585226522059445336812012500000 ≤ (57278382096374511291990655005977013515209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13414830798574557029962066602975435345184 rfl
  have hInt18 : (57278382096374511291990655005977013515209 : Int) * 1099511627776 < ((1288647312951 : Int)+1) * 48871593105585226522059445336812012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35456762307010669492097378733836577154815 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK)) = N3.frac (1288647312951) 1099511627776 := root129_rdn_cert (1288647312951 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P05LogDown = N3.frac (1288647312951) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288647312951 : Int) * 1099511627776 = (1288647312951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK)) = q11EdgeS000G027082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P05LogUp_exact : rup (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK) = q11EdgeS000G027082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogArgument = N3.frac (57278382096374511291990655005977013515209) (24435796552792613261029722668406006250000) := rfl
  have hInt10 : (24435796552792613261029722668406006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48871593105585226522059445336812012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57278382096374511291990655005977013515209 : Int) * 1 * (48871593105585226522059445336812012500000 : Int) = (57278382096374511291990655005977013515209 : Int) * 24435796552792613261029722668406006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK) = N3.frac (57278382096374511291990655005977013515209) (48871593105585226522059445336812012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48871593105585226522059445336812012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288647312952 : Int)-1) * 48871593105585226522059445336812012500000 < (57278382096374511291990655005977013515209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13414830798574557029962066602975435345183 rfl
  have hInt18 : (57278382096374511291990655005977013515209 : Int) * 1099511627776 ≤ (1288647312952 : Int) * 48871593105585226522059445336812012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35456762307010669492097378733836577154816 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK)) = N3.frac (1288647312952) 1099511627776 := root129_rup_cert (1288647312952 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P05LogUp = N3.frac (161080914119) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288647312952 : Int) * 137438953472 = (161080914119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P05LogArgument / pow2z q11EdgeS000G027082P05LogK)) = q11EdgeS000G027082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P05LogY_exact : logCoordinate q11EdgeS000G027082P05LogDown = q11EdgeS000G027082P05LogY := by
  have hBridge1 : q11EdgeS000G027082P05LogDown = N3.frac (1288647312951) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288647312951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189135685175 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P05LogDown - (1 : Rat)) = N3.frac (189135685175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288647312951 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388158940727 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P05LogDown + (1 : Rat)) = N3.frac (2388158940727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189135685175 : Int) * 1099511627776 * (2388158940727 : Int) = (189135685175 : Int) * 1099511627776 * (2388158940727 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P05LogDown - (1 : Rat)) / (q11EdgeS000G027082P05LogDown + (1 : Rat))) = N3.frac (189135685175) (2388158940727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P05LogDown = ((q11EdgeS000G027082P05LogDown - (1 : Rat)) / (q11EdgeS000G027082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P05LogDown = N3.frac (189135685175) (2388158940727) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt23 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189135685175 : Int) * 2388158940727 = (189135685175 : Int) * 2388158940727 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P05LogDown = q11EdgeS000G027082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P05LogH0 : Rat := ((598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876 : Rat) / 597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251)
def q11EdgeS000G027082P05LogH1 : Rat := ((35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273 : Rat) / 104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819)
def q11EdgeS000G027082P05LogH2 : Rat := ((18448684968077049704856930147558487250807589211185561191426136983149203807136 : Rat) / 91829995446536846158946807225133141675384875504595783495724261479824651645055)
def q11EdgeS000G027082P05LogH3 : Rat := ((462289881554502528995339089343992955901038590172537 : Rat) / 3220238988353932356428139765201316797943284307400259)
def q11EdgeS000G027082P05LogH4 : Rat := ((63058285154576924125199444 : Rat) / 564627009491256363229564371)
def q11EdgeS000G027082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P05LogP1 : Rat := ((35772307406616714780625 : Rat) / 5703303126174306699288529)
def q11EdgeS000G027082P05LogP2 : Rat := ((1279657977193485070265063042738141341875390625 : Rat) / 32527666549029619761900401668700169676194790983841)
def q11EdgeS000G027082P05LogP3 : Rat := ((45776318535494669062673256465086239107647861820805393405383056640625 : Rat) / 185515142316236052846357186313400286212898738393122794940857093898635659889)
def q11EdgeS000G027082P05LogP4 : Rat := ((1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625 : Rat) / 1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281)
def q11EdgeS000G027082P05LogP5 : Rat := ((58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625 : Rat) / 6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649)
def q11EdgeS000G027082P05LogP6 : Rat := ((2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625 : Rat) / 34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321)
theorem q11EdgeS000G027082P05LogH6_exact : hsum (q11EdgeS000G027082P05LogY ^ 2) 6 0 = q11EdgeS000G027082P05LogH6 := by
  have hBridge1 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt2 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge6 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge8 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P05LogH5_exact : hsum (q11EdgeS000G027082P05LogY ^ 2) 5 1 = q11EdgeS000G027082P05LogH5 := by
  have hBridge1 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt2 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge6 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge8 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35772307406616714780625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5703303126174306699288529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH6)) = q11EdgeS000G027082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 5 0 q11EdgeS000G027082P05LogH6 q11EdgeS000G027082P05LogH5 q11EdgeS000G027082P05LogH6_exact hBridge32
theorem q11EdgeS000G027082P05LogH4_exact : hsum (q11EdgeS000G027082P05LogY ^ 2) 4 2 = q11EdgeS000G027082P05LogH4 := by
  have hBridge1 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt2 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge6 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge8 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogH4 = N3.frac (63058285154576924125199444) (564627009491256363229564371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62736334387917373692173819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35772307406616714780625 : Int) * (1 : Int) * (62736334387917373692173819 : Int) = (35772307406616714780625 : Int) * 5703303126174306699288529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH5) = N3.frac (35772307406616714780625) (62736334387917373692173819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62736334387917373692173819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564627009491256363229564371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62736334387917373692173819 + (35772307406616714780625 : Int) * 9) * (564627009491256363229564371 : Int) = (63058285154576924125199444 : Int) * 9 * 62736334387917373692173819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH5)) = N3.frac (63058285154576924125199444) (564627009491256363229564371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564627009491256363229564371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564627009491256363229564371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63058285154576924125199444 : Int) * 564627009491256363229564371 = (63058285154576924125199444 : Int) * 564627009491256363229564371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH5)) = q11EdgeS000G027082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 4 1 q11EdgeS000G027082P05LogH5 q11EdgeS000G027082P05LogH4 q11EdgeS000G027082P05LogH5_exact hBridge32
theorem q11EdgeS000G027082P05LogH3_exact : hsum (q11EdgeS000G027082P05LogY ^ 2) 3 3 = q11EdgeS000G027082P05LogH3 := by
  have hBridge1 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt2 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge6 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge8 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogH3 = N3.frac (462289881554502528995339089343992955901038590172537) (3220238988353932356428139765201316797943284307400259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P05LogH4 = N3.frac (63058285154576924125199444) (564627009491256363229564371) := rfl
  have hInt19 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564627009491256363229564371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3220238988353932356428139765201316797943284307400259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35772307406616714780625 : Int) * (63058285154576924125199444 : Int) * (3220238988353932356428139765201316797943284307400259 : Int) = (2255740361083620934176265743804841909140831972500 : Int) * 5703303126174306699288529 * 564627009491256363229564371 := rfl
  have hBridge23 : ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH4) = N3.frac (2255740361083620934176265743804841909140831972500) (3220238988353932356428139765201316797943284307400259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3220238988353932356428139765201316797943284307400259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3220238988353932356428139765201316797943284307400259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3220238988353932356428139765201316797943284307400259 + (2255740361083620934176265743804841909140831972500 : Int) * 7) * (3220238988353932356428139765201316797943284307400259 : Int) = (462289881554502528995339089343992955901038590172537 : Int) * 7 * 3220238988353932356428139765201316797943284307400259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH4)) = N3.frac (462289881554502528995339089343992955901038590172537) (3220238988353932356428139765201316797943284307400259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3220238988353932356428139765201316797943284307400259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3220238988353932356428139765201316797943284307400259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462289881554502528995339089343992955901038590172537 : Int) * 3220238988353932356428139765201316797943284307400259 = (462289881554502528995339089343992955901038590172537 : Int) * 3220238988353932356428139765201316797943284307400259 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH4)) = q11EdgeS000G027082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 3 2 q11EdgeS000G027082P05LogH4 q11EdgeS000G027082P05LogH3 q11EdgeS000G027082P05LogH4_exact hBridge32
theorem q11EdgeS000G027082P05LogH2_exact : hsum (q11EdgeS000G027082P05LogY ^ 2) 2 4 = q11EdgeS000G027082P05LogH2 := by
  have hBridge1 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt2 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge6 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge8 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogH2 = N3.frac (18448684968077049704856930147558487250807589211185561191426136983149203807136) (91829995446536846158946807225133141675384875504595783495724261479824651645055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P05LogH3 = N3.frac (462289881554502528995339089343992955901038590172537) (3220238988353932356428139765201316797943284307400259) := rfl
  have hInt19 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3220238988353932356428139765201316797943284307400259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18365999089307369231789361445026628335076975100919156699144852295964930329011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35772307406616714780625 : Int) * (462289881554502528995339089343992955901038590172537 : Int) * (18365999089307369231789361445026628335076975100919156699144852295964930329011 : Int) = (16537175753936094613513740506371783146122822053280898456256937436854695625 : Int) * 5703303126174306699288529 * 3220238988353932356428139765201316797943284307400259 := rfl
  have hBridge23 : ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH3) = N3.frac (16537175753936094613513740506371783146122822053280898456256937436854695625) (18365999089307369231789361445026628335076975100919156699144852295964930329011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18365999089307369231789361445026628335076975100919156699144852295964930329011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91829995446536846158946807225133141675384875504595783495724261479824651645055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18365999089307369231789361445026628335076975100919156699144852295964930329011 + (16537175753936094613513740506371783146122822053280898456256937436854695625 : Int) * 5) * (91829995446536846158946807225133141675384875504595783495724261479824651645055 : Int) = (18448684968077049704856930147558487250807589211185561191426136983149203807136 : Int) * 5 * 18365999089307369231789361445026628335076975100919156699144852295964930329011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH3)) = N3.frac (18448684968077049704856930147558487250807589211185561191426136983149203807136) (91829995446536846158946807225133141675384875504595783495724261479824651645055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91829995446536846158946807225133141675384875504595783495724261479824651645055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91829995446536846158946807225133141675384875504595783495724261479824651645055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18448684968077049704856930147558487250807589211185561191426136983149203807136 : Int) * 91829995446536846158946807225133141675384875504595783495724261479824651645055 = (18448684968077049704856930147558487250807589211185561191426136983149203807136 : Int) * 91829995446536846158946807225133141675384875504595783495724261479824651645055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH3)) = q11EdgeS000G027082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 2 3 q11EdgeS000G027082P05LogH3 q11EdgeS000G027082P05LogH2 q11EdgeS000G027082P05LogH3_exact hBridge32
theorem q11EdgeS000G027082P05LogH1_exact : hsum (q11EdgeS000G027082P05LogY ^ 2) 1 5 = q11EdgeS000G027082P05LogH1 := by
  have hBridge1 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt2 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge6 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge8 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogH1 = N3.frac (35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273) (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P05LogH2 = N3.frac (18448684968077049704856930147558487250807589211185561191426136983149203807136) (91829995446536846158946807225133141675384875504595783495724261479824651645055) := rfl
  have hInt19 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91829995446536846158946807225133141675384875504595783495724261479824651645055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35772307406616714780625 : Int) * (18448684968077049704856930147558487250807589211185561191426136983149203807136 : Int) * (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) = (131990405985176219087718209864951841794636676872907522076556160774123328850693717799355458609908000 : Int) * 5703303126174306699288529 * 91829995446536846158946807225133141675384875504595783495724261479824651645055 := rfl
  have hBridge23 : ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH2) = N3.frac (131990405985176219087718209864951841794636676872907522076556160774123328850693717799355458609908000) (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 + (131990405985176219087718209864951841794636676872907522076556160774123328850693717799355458609908000 : Int) * 3) * (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) = (35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273 : Int) * 3 * 104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH2)) = N3.frac (35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273) (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273 : Int) * 104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 = (35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273 : Int) * 104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH2)) = q11EdgeS000G027082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 1 4 q11EdgeS000G027082P05LogH2 q11EdgeS000G027082P05LogH1 q11EdgeS000G027082P05LogH2_exact hBridge32
theorem q11EdgeS000G027082P05LogH0_exact : hsum (q11EdgeS000G027082P05LogY ^ 2) 0 6 = q11EdgeS000G027082P05LogH0 := by
  have hBridge1 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt2 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge6 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge8 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P05LogH0 = N3.frac (598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876) (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P05LogH1 = N3.frac (35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273) (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819) := rfl
  have hInt19 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35772307406616714780625 : Int) * (35047610413105572484052311803655079151982670598291445309794726909230737669390836351767141034472646273 : Int) * (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) = (1253733893564953569398483199184779163603001127239301523733840819948866447063201013404139013832977693290214431446816418860625 : Int) * 5703303126174306699288529 * 104746860021361188794893780781370381930564101764255613363154512245369843021620427901903356727588214819 := rfl
  have hBridge23 : ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH1) = N3.frac (1253733893564953569398483199184779163603001127239301523733840819948866447063201013404139013832977693290214431446816418860625) (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 + (1253733893564953569398483199184779163603001127239301523733840819948866447063201013404139013832977693290214431446816418860625 : Int) * 1) * (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) = (598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876 : Int) * 1 * 597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH1)) = N3.frac (598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876) (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876 : Int) * 597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 = (598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876 : Int) * 597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P05LogY ^ 2) * q11EdgeS000G027082P05LogH1)) = q11EdgeS000G027082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 0 5 q11EdgeS000G027082P05LogH1 q11EdgeS000G027082P05LogH0 q11EdgeS000G027082P05LogH1_exact hBridge32
theorem q11EdgeS000G027082P05LogP0_exact : (q11EdgeS000G027082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P05LogP0 := by
  have hBridge1 : q11EdgeS000G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P05LogP1_exact : (q11EdgeS000G027082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P05LogP1 := by
  have hBridge1 : q11EdgeS000G027082P05LogP1 = N3.frac (35772307406616714780625) (5703303126174306699288529) := rfl
  have hBridge2 : q11EdgeS000G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt4 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge8 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge10 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35772307406616714780625 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 1 * 5703303126174306699288529 := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogP0 * (q11EdgeS000G027082P05LogY ^ 2)) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35772307406616714780625 : Int) * 5703303126174306699288529 = (35772307406616714780625 : Int) * 5703303126174306699288529 := rfl
  have hBridge19 : (q11EdgeS000G027082P05LogP0 * (q11EdgeS000G027082P05LogY ^ 2)) = q11EdgeS000G027082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 0 q11EdgeS000G027082P05LogP0 q11EdgeS000G027082P05LogP1 q11EdgeS000G027082P05LogP0_exact hBridge19
theorem q11EdgeS000G027082P05LogP2_exact : (q11EdgeS000G027082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P05LogP2 := by
  have hBridge1 : q11EdgeS000G027082P05LogP2 = N3.frac (1279657977193485070265063042738141341875390625) (32527666549029619761900401668700169676194790983841) := rfl
  have hBridge2 : q11EdgeS000G027082P05LogP1 = N3.frac (35772307406616714780625) (5703303126174306699288529) := rfl
  have hBridge3 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt4 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge8 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge10 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge9.trans hBridge8
  have hInt11 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32527666549029619761900401668700169676194790983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35772307406616714780625 : Int) * (35772307406616714780625 : Int) * (32527666549029619761900401668700169676194790983841 : Int) = (1279657977193485070265063042738141341875390625 : Int) * 5703303126174306699288529 * 5703303126174306699288529 := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogP1 * (q11EdgeS000G027082P05LogY ^ 2)) = N3.frac (1279657977193485070265063042738141341875390625) (32527666549029619761900401668700169676194790983841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32527666549029619761900401668700169676194790983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32527666549029619761900401668700169676194790983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1279657977193485070265063042738141341875390625 : Int) * 32527666549029619761900401668700169676194790983841 = (1279657977193485070265063042738141341875390625 : Int) * 32527666549029619761900401668700169676194790983841 := rfl
  have hBridge19 : (q11EdgeS000G027082P05LogP1 * (q11EdgeS000G027082P05LogY ^ 2)) = q11EdgeS000G027082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 1 q11EdgeS000G027082P05LogP1 q11EdgeS000G027082P05LogP2 q11EdgeS000G027082P05LogP1_exact hBridge19
theorem q11EdgeS000G027082P05LogP3_exact : (q11EdgeS000G027082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P05LogP3 := by
  have hBridge1 : q11EdgeS000G027082P05LogP3 = N3.frac (45776318535494669062673256465086239107647861820805393405383056640625) (185515142316236052846357186313400286212898738393122794940857093898635659889) := rfl
  have hBridge2 : q11EdgeS000G027082P05LogP2 = N3.frac (1279657977193485070265063042738141341875390625) (32527666549029619761900401668700169676194790983841) := rfl
  have hBridge3 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt4 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge8 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge10 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge9.trans hBridge8
  have hInt11 : (32527666549029619761900401668700169676194790983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185515142316236052846357186313400286212898738393122794940857093898635659889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1279657977193485070265063042738141341875390625 : Int) * (35772307406616714780625 : Int) * (185515142316236052846357186313400286212898738393122794940857093898635659889 : Int) = (45776318535494669062673256465086239107647861820805393405383056640625 : Int) * 32527666549029619761900401668700169676194790983841 * 5703303126174306699288529 := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogP2 * (q11EdgeS000G027082P05LogY ^ 2)) = N3.frac (45776318535494669062673256465086239107647861820805393405383056640625) (185515142316236052846357186313400286212898738393122794940857093898635659889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185515142316236052846357186313400286212898738393122794940857093898635659889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185515142316236052846357186313400286212898738393122794940857093898635659889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45776318535494669062673256465086239107647861820805393405383056640625 : Int) * 185515142316236052846357186313400286212898738393122794940857093898635659889 = (45776318535494669062673256465086239107647861820805393405383056640625 : Int) * 185515142316236052846357186313400286212898738393122794940857093898635659889 := rfl
  have hBridge19 : (q11EdgeS000G027082P05LogP2 * (q11EdgeS000G027082P05LogY ^ 2)) = q11EdgeS000G027082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 2 q11EdgeS000G027082P05LogP2 q11EdgeS000G027082P05LogP3 q11EdgeS000G027082P05LogP2_exact hBridge19
theorem q11EdgeS000G027082P05LogP4_exact : (q11EdgeS000G027082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P05LogP4 := by
  have hBridge1 : q11EdgeS000G027082P05LogP4 = N3.frac (1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625) (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281) := rfl
  have hBridge2 : q11EdgeS000G027082P05LogP3 = N3.frac (45776318535494669062673256465086239107647861820805393405383056640625) (185515142316236052846357186313400286212898738393122794940857093898635659889) := rfl
  have hBridge3 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt4 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge8 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge10 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge9.trans hBridge8
  have hInt11 : (185515142316236052846357186313400286212898738393122794940857093898635659889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45776318535494669062673256465086239107647861820805393405383056640625 : Int) * (35772307406616714780625 : Int) * (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 : Int) = (1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625 : Int) * 185515142316236052846357186313400286212898738393122794940857093898635659889 * 5703303126174306699288529 := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogP3 * (q11EdgeS000G027082P05LogY ^ 2)) = N3.frac (1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625) (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625 : Int) * 1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 = (1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625 : Int) * 1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 := rfl
  have hBridge19 : (q11EdgeS000G027082P05LogP3 * (q11EdgeS000G027082P05LogY ^ 2)) = q11EdgeS000G027082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 3 q11EdgeS000G027082P05LogP3 q11EdgeS000G027082P05LogP4 q11EdgeS000G027082P05LogP3_exact hBridge19
theorem q11EdgeS000G027082P05LogP5_exact : (q11EdgeS000G027082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P05LogP5 := by
  have hBridge1 : q11EdgeS000G027082P05LogP5 = N3.frac (58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625) (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649) := rfl
  have hBridge2 : q11EdgeS000G027082P05LogP4 = N3.frac (1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625) (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281) := rfl
  have hBridge3 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt4 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge8 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge10 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge9.trans hBridge8
  have hInt11 : (1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1637524538594921956227623326510985363396118461575440766262696188587164801438964996337890625 : Int) * (35772307406616714780625 : Int) * (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 : Int) = (58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625 : Int) * 1058049091124860492877714957387579615460243452164198114779338507528988313349701291938417744723113281 * 5703303126174306699288529 := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogP4 * (q11EdgeS000G027082P05LogY ^ 2)) = N3.frac (58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625) (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625 : Int) * 6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 = (58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625 : Int) * 6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 := rfl
  have hBridge19 : (q11EdgeS000G027082P05LogP4 * (q11EdgeS000G027082P05LogY ^ 2)) = q11EdgeS000G027082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 4 q11EdgeS000G027082P05LogP4 q11EdgeS000G027082P05LogP5 q11EdgeS000G027082P05LogP4_exact hBridge19
theorem q11EdgeS000G027082P05LogP6_exact : (q11EdgeS000G027082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P05LogP6 := by
  have hBridge1 : q11EdgeS000G027082P05LogP6 = N3.frac (2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625) (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321) := rfl
  have hBridge2 : q11EdgeS000G027082P05LogP5 = N3.frac (58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625) (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649) := rfl
  have hBridge3 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hInt4 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge8 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge10 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge9.trans hBridge8
  have hInt11 : (6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58578031180495745115341039384701192427746924839707889252700372252577988684123163964682840665149044895172119140625 : Int) * (35772307406616714780625 : Int) * (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 : Int) = (2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625 : Int) * 6034374689058300750102574927767731992462953294759747934056542472580947109654951269427012056869498852406826684481384570853649 * 5703303126174306699288529 := rfl
  have hBridge15 : (q11EdgeS000G027082P05LogP5 * (q11EdgeS000G027082P05LogY ^ 2)) = N3.frac (2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625) (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625 : Int) * 34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 = (2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625 : Int) * 34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 := rfl
  have hBridge19 : (q11EdgeS000G027082P05LogP5 * (q11EdgeS000G027082P05LogY ^ 2)) = q11EdgeS000G027082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05LogY ^ 2) 5 q11EdgeS000G027082P05LogP5 q11EdgeS000G027082P05LogP6 q11EdgeS000G027082P05LogP5_exact hBridge19
def q11EdgeS000G027082P05LogPositive : QI := ⟨((936645530789 : Rat) / 1099511627776), ((936645530791 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P05LogPositive_exact : logPos q11EdgeS000G027082P05LogArgument q11EdgeS000G027082P05LogK = q11EdgeS000G027082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P05LogArgument q11EdgeS000G027082P05LogK q11EdgeS000G027082P05LogDown q11EdgeS000G027082P05LogUp q11EdgeS000G027082P05LogY q11EdgeS000G027082P05LogH0 q11EdgeS000G027082P05LogP6 q11EdgeS000G027082P05LogPositive
    q11EdgeS000G027082P05LogDown_exact q11EdgeS000G027082P05LogUp_exact q11EdgeS000G027082P05LogY_exact q11EdgeS000G027082P05LogH0_exact q11EdgeS000G027082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P05LogDown = N3.frac (1288647312951) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P05LogUp = N3.frac (161080914119) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G027082P05LogY = N3.frac (189135685175) (2388158940727) := rfl
  have hBridge7 : q11EdgeS000G027082P05LogH0 = N3.frac (598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876) (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251) := rfl
  have hBridge8 : q11EdgeS000G027082P05LogP6 = N3.frac (2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625) (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288647312951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288647312950 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388158940727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388158940726 rfl
  have hInt15 : (0 : Int) * 2388158940727 ≤ (189135685175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189135685175 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G027082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189135685175 : Int) * (598656828110336727829553401048190246417435377308454346995331545605462630302903376686678332643913364081566056195103888933371876 : Int) * (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 : Int) = (113227369369340737518010073121501025449913729153519160239169234404380934805197347941456027739433123408906230625483527513720389690335138300 : Int) * 2388158940727 * 597403094216771774260154917849005467253832376181215045471597704785513763855840175673274193630080386388275841763657072514511251 := rfl
  have hBridge21 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0) = N3.frac (113227369369340737518010073121501025449913729153519160239169234404380934805197347941456027739433123408906230625483527513720389690335138300) (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (113227369369340737518010073121501025449913729153519160239169234404380934805197347941456027739433123408906230625483527513720389690335138300 : Int) * (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 : Int) = (226454738738681475036020146243002050899827458307038320478338468808761869610394695882912055478866246817812461250967055027440779380670276600 : Int) * 1 * 1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) = N3.frac (226454738738681475036020146243002050899827458307038320478338468808761869610394695882912055478866246817812461250967055027440779380670276600) (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82190562935413403894866104426040927479752100090527825880745476291442624607025193173485288635042578905392264553546331007450341650783620806934532548535494998657367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189135685175 : Int) * (2095471338663072803389926430624637613406317920206461745506540146039413392460247724292009053051989428125901313484348392546176910400390625 : Int) * (82190562935413403894866104426040927479752100090527825880745476291442624607025193173485288635042578905392264553546331007450341650783620806934532548535494998657367 : Int) = (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375 : Int) * 2388158940727 * 34415868028613316598628156323145836278729872608852076023930809656263885847950031400349599766164818106867896233846718110580938798148534578138483492321 := rfl
  have hBridge31 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) = N3.frac (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375) (82190562935413403894866104426040927479752100090527825880745476291442624607025193173485288635042578905392264553546331007450341650783620806934532548535494998657367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388158940727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189135685175 : Int) * (189135685175 : Int) * (5703303126174306699288529 : Int) = (35772307406616714780625 : Int) * 2388158940727 * 2388158940727 := rfl
  have hBridge36 : (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) = N3.frac (35772307406616714780625) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G027082P05LogY ^ 2) = (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogY) := pow_two q11EdgeS000G027082P05LogY
  have hBridge38 : (q11EdgeS000G027082P05LogY ^ 2) = N3.frac (35772307406616714780625) (5703303126174306699288529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5703303126174306699288529 - (35772307406616714780625 : Int) * 1) * (5703303126174306699288529 : Int) = (5667530818767689984507904 : Int) * 1 * 5703303126174306699288529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2)) = N3.frac (5667530818767689984507904) (5703303126174306699288529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82190562935413403894866104426040927479752100090527825880745476291442624607025193173485288635042578905392264553546331007450341650783620806934532548535494998657367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5703303126174306699288529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81675046572666489259420773890930514408204534294838149386021660828669319666065061675654381498894315436810369125201429244688731946170244259439803268349555210452992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5667530818767689984507904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375 : Int) * 5703303126174306699288529 * (81675046572666489259420773890930514408204534294838149386021660828669319666065061675654381498894315436810369125201429244688731946170244259439803268349555210452992 : Int) = (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375 : Int) * 82190562935413403894866104426040927479752100090527825880745476291442624607025193173485288635042578905392264553546331007450341650783620806934532548535494998657367 * (5667530818767689984507904 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))) = N3.frac (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375) (81675046572666489259420773890930514408204534294838149386021660828669319666065061675654381498894315436810369125201429244688731946170244259439803268349555210452992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81675046572666489259420773890930514408204534294838149386021660828669319666065061675654381498894315436810369125201429244688731946170244259439803268349555210452992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375 : Int) * (40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 : Int) = (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375 : Int) * 1 * 81675046572666489259420773890930514408204534294838149386021660828669319666065061675654381498894315436810369125201429244688731946170244259439803268349555210452992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2)))) = N3.frac (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375) (40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G027082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G027082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G027082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G027082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((161080914119 : Int) * 1099511627776 - (1288647312951 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G027082P05LogUp - q11EdgeS000G027082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288647312951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288647312951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288647312951 : Int) = (1 : Int) * 1099511627776 * (1288647312951 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G027082P05LogUp - q11EdgeS000G027082P05LogDown) / q11EdgeS000G027082P05LogDown) = N3.frac (1) (1288647312951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((226454738738681475036020146243002050899827458307038320478338468808761869610394695882912055478866246817812461250967055027440779380670276600 : Int) * 40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 - (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375 : Int) * 1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477) * (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) = (213906535142897378383619325092961548244267653873439697928161542060711633908854246713020440167107243097346975976790813222089385539511541297157719525821503385390025 : Int) * 1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 * 40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) = N3.frac (213906535142897378383619325092961548244267653873439697928161542060711633908854246713020440167107243097346975976790813222089385539511541297157719525821503385390025) (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G027082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((213906535142897378383619325092961548244267653873439697928161542060711633908854246713020440167107243097346975976790813222089385539511541297157719525821503385390025 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368) * (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 : Int) = (547417736689093780717135316999888285721473476929152044567664637557513442561562973057102074168542075977106687868449464360657384754268780449271882506361314889265577217483880572253 : Int) * 1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) + ((q11EdgeS000G027082P05LogK : Rat) * L2.lo)) = N3.frac (547417736689093780717135316999888285721473476929152044567664637557513442561562973057102074168542075977106687868449464360657384754268780449271882506361314889265577217483880572253) (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((226454738738681475036020146243002050899827458307038320478338468808761869610394695882912055478866246817812461250967055027440779380670276600 : Int) * 40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 + (396328407402614743140061798149032938247680705512130119698805947964809014538040132284203624026290945385448761090294699862631032775342464447021484375 : Int) * 1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477) * (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) = (213906535142923536058507897666008792322945490047364044854725342648611755101419924107979950815838000536532711179186252840321344989702474945320892128475006803358775 : Int) * 1426693540671757860134643932733200602007344013132147908389245912824857009024442093068496092303437866440883703598179541781937015524283619477 * 40837523286333244629710386945465257204102267147419074693010830414334659833032530837827190749447157718405184562600714622344365973085122129719901634174777605226496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) = N3.frac (213906535142923536058507897666008792322945490047364044854725342648611755101419924107979950815838000536532711179186252840321344989702474945320892128475006803358775) (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288647312951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((213906535142923536058507897666008792322945490047364044854725342648611755101419924107979950815838000536532711179186252840321344989702474945320892128475006803358775 : Int) * 1288647312951 + (1 : Int) * 1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368) * (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) = (213906535143969313483335570562880768915618585809118336820715566826577257434635399790904555514184663619941276588420447856734108920512447859703167104813306301887543 : Int) * 1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 * 1288647312951 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) + ((q11EdgeS000G027082P05LogUp - q11EdgeS000G027082P05LogDown) / q11EdgeS000G027082P05LogDown)) = N3.frac (213906535143969313483335570562880768915618585809118336820715566826577257434635399790904555514184663619941276588420447856734108920512447859703167104813306301887543) (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G027082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((213906535143969313483335570562880768915618585809118336820715566826577257434635399790904555514184663619941276588420447856734108920512447859703167104813306301887543 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368) * (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 : Int) = (547417736689604919204504798915537803612466297051336317515114035398838464777716361310102886280190394287006303111579857789150929557681566048543090151826980681148223183979283700387 : Int) * 1347638268448997072780442769200353487735374815864829464869357403673043774490073517648297294731756204707371090565823582537364077111809030280756753927767660972474368 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) + ((q11EdgeS000G027082P05LogUp - q11EdgeS000G027082P05LogDown) / q11EdgeS000G027082P05LogDown)) + ((q11EdgeS000G027082P05LogK : Rat) * L2.hi)) = N3.frac (547417736689604919204504798915537803612466297051336317515114035398838464777716361310102886280190394287006303111579857789150929557681566048543090151826980681148223183979283700387) (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936645530789 : Int) * 642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 ≤ (547417736689093780717135316999888285721473476929152044567664637557513442561562973057102074168542075977106687868449464360657384754268780449271882506361314889265577217483880572253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548279452718849608972160250666381508235233599210339773354802320446386633757492010247866524863927373228969055849542617814247562747435811384810773512077596583922295039078409699328 rfl
  have hInt114 : (547417736689093780717135316999888285721473476929152044567664637557513442561562973057102074168542075977106687868449464360657384754268780449271882506361314889265577217483880572253 : Int) * 1099511627776 < ((936645530789 : Int)+1) * 642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94324549494150246441487767789292418945712186247666830300706390258914543501034561811906583967362015764947975708410063983430467796754133016337428395923187800077704960921590300671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) + ((q11EdgeS000G027082P05LogK : Rat) * L2.lo))) = N3.frac (936645530789) 1099511627776 := root129_rdn_cert (936645530789 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936645530791 : Int)-1) * 642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 < (547417736689604919204504798915537803612466297051336317515114035398838464777716361310102886280190394287006303111579857789150929557681566048543090151826980681148223183979283700387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467678160772431230980108376845857762325884970829501897605589347303260295853605279716471731403349155365452904673820842325347346508423024538913071956564926387203746475015051149311 rfl
  have hInt118 : (547417736689604919204504798915537803612466297051336317515114035398838464777716361310102886280190394287006303111579857789150929557681566048543090151826980681148223183979283700387 : Int) * 1099511627776 ≤ (936645530791 : Int) * 642604002212999855413648018455673927180945785458006603655508710705301177258526572059773108831289388993917031557952681797678030544189944401148201908000784384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174925841440568624433539641609816164855060814628504706049919363402040881404921292343301377427940233628464126884131839472330684035766919862235129951435857996796253524984948850688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) + ((q11EdgeS000G027082P05LogUp - q11EdgeS000G027082P05LogDown) / q11EdgeS000G027082P05LogDown)) + ((q11EdgeS000G027082P05LogK : Rat) * L2.hi))) = N3.frac (936645530791) 1099511627776 := root129_rup_cert (936645530791 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G027082P05LogPositive.lo = N3.frac (936645530789) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G027082P05LogPositive.hi = N3.frac (936645530791) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936645530789 : Int) * 1099511627776 = (936645530789 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) + ((q11EdgeS000G027082P05LogK : Rat) * L2.lo))) = q11EdgeS000G027082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936645530791 : Int) * 1099511627776 = (936645530791 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P05LogY * q11EdgeS000G027082P05LogP6) / ((1 : Rat) - (q11EdgeS000G027082P05LogY ^ 2))))) + ((q11EdgeS000G027082P05LogUp - q11EdgeS000G027082P05LogDown) / q11EdgeS000G027082P05LogDown)) + ((q11EdgeS000G027082P05LogK : Rat) * L2.hi))) = q11EdgeS000G027082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G027082P05LogValue : QI := ⟨((936645530789 : Rat) / 1099511627776), ((936645530791 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082P05LogValue_exact : logI q11EdgeS000G027082P05LogArgument = q11EdgeS000G027082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P05LogArgument q11EdgeS000G027082P05LogK q11EdgeS000G027082P05LogPositive q11EdgeS000G027082P05LogValue q11EdgeS000G027082P05LogK_exact q11EdgeS000G027082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P05LogArgument = N3.frac (57278382096374511291990655005977013515209) (24435796552792613261029722668406006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24435796552792613261029722668406006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24435796552792613261029722668406006249999 rfl
  have hInt7 : (0 : Int) * 24435796552792613261029722668406006250000 < (57278382096374511291990655005977013515209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57278382096374511291990655005977013515208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P05LogPositive.lo = N3.frac (936645530789) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082P05LogPositive.hi = N3.frac (936645530791) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082P05LogValue.lo = N3.frac (936645530789) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082P05LogValue.hi = N3.frac (936645530791) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936645530789 : Int) * 1099511627776 = (936645530789 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082P05LogPositive.lo = q11EdgeS000G027082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936645530791 : Int) * 1099511627776 = (936645530791 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082P05LogPositive.hi = q11EdgeS000G027082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P05AtanMagnitude : Rat := ((239209964258636520797 : Rat) / 7548184931250000000)
def q11EdgeS000G027082P05AtanReduced : Rat := ((7548184931250000000 : Rat) / 239209964258636520797)
def q11EdgeS000G027082P05AtanRatio : Rat := ((7548184931250000000 : Rat) / 239209964258636520797)
def q11EdgeS000G027082P05AtanDown : Rat := ((34694696461 : Rat) / 1099511627776)
def q11EdgeS000G027082P05AtanUp : Rat := ((17347348231 : Rat) / 549755813888)
def q11EdgeS000G027082P05AtanIndex : Nat := 0
theorem q11EdgeS000G027082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P05AtanArgument = q11EdgeS000G027082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P05AtanArgument = N3.frac (239209964258636520797) (7548184931250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt5 : (0 : Int) * 7548184931250000000 ≤ (239209964258636520797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239209964258636520797 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P05AtanMagnitude = N3.frac (239209964258636520797) (7548184931250000000) := rfl
  have hInt8 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239209964258636520797 : Int) * 7548184931250000000 = (239209964258636520797 : Int) * 7548184931250000000 := rfl
  have hBridge11 : q11EdgeS000G027082P05AtanArgument = q11EdgeS000G027082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P05AtanMagnitude = q11EdgeS000G027082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P05AtanMagnitude = N3.frac (239209964258636520797) (7548184931250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt5 : (1 : Int) * 7548184931250000000 < (239209964258636520797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231661779327386520796 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7548184931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7548184931250000000 * (239209964258636520797 : Int) = (7548184931250000000 : Int) * 1 * (239209964258636520797 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P05AtanMagnitude) = N3.frac (7548184931250000000) (239209964258636520797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P05AtanReduced = N3.frac (7548184931250000000) (239209964258636520797) := rfl
  have hInt14 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7548184931250000000 : Int) * 239209964258636520797 = (7548184931250000000 : Int) * 239209964258636520797 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P05AtanMagnitude) = q11EdgeS000G027082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P05AtanIndex_exact : atIdx q11EdgeS000G027082P05AtanReduced = q11EdgeS000G027082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P05AtanReduced = N3.frac (7548184931250000000) (239209964258636520797) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (239209964258636520797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239209964258636520796 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7548184931250000000 : Int) * 8 < (1 : Int) * 239209964258636520797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178824484808636520796 rfl
  have hBridge13 : q11EdgeS000G027082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P05AtanIndex]
theorem q11EdgeS000G027082P05AtanRatio_exact : (q11EdgeS000G027082P05AtanReduced - (q11EdgeS000G027082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P05AtanReduced * ((q11EdgeS000G027082P05AtanIndex : Rat) / 4)) = q11EdgeS000G027082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P05AtanReduced = N3.frac (7548184931250000000) (239209964258636520797) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7548184931250000000 : Int) * 1 - (0 : Int) * 239209964258636520797) * (239209964258636520797 : Int) = (7548184931250000000 : Int) * 239209964258636520797 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P05AtanReduced - ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (7548184931250000000) (239209964258636520797) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7548184931250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239209964258636520797 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P05AtanReduced * ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P05AtanReduced * ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7548184931250000000 : Int) * 1 * (239209964258636520797 : Int) = (7548184931250000000 : Int) * 239209964258636520797 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P05AtanReduced - ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P05AtanReduced * ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7548184931250000000) (239209964258636520797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P05AtanRatio = N3.frac (7548184931250000000) (239209964258636520797) := rfl
  have hInt35 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239209964258636520797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7548184931250000000 : Int) * 239209964258636520797 = (7548184931250000000 : Int) * 239209964258636520797 := rfl
  have hBridge38 : ((q11EdgeS000G027082P05AtanReduced - ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P05AtanReduced * ((q11EdgeS000G027082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P05AtanDown_exact : rdn q11EdgeS000G027082P05AtanRatio = q11EdgeS000G027082P05AtanDown := by
  have hBridge1 : q11EdgeS000G027082P05AtanRatio = N3.frac (7548184931250000000) (239209964258636520797) := rfl
  have hInt2 : 0 < (239209964258636520797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34694696461 : Int) * 239209964258636520797 ≤ (7548184931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112909163618971200583 rfl
  have hInt4 : (7548184931250000000 : Int) * 1099511627776 < ((34694696461 : Int)+1) * 239209964258636520797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126300800639665320213 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P05AtanRatio) = N3.frac (34694696461) 1099511627776 := root129_rdn_cert (34694696461 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34694696461 : Int) * 1099511627776 = (34694696461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P05AtanRatio) = q11EdgeS000G027082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P05AtanUp_exact : rup q11EdgeS000G027082P05AtanRatio = q11EdgeS000G027082P05AtanUp := by
  have hBridge1 : q11EdgeS000G027082P05AtanRatio = N3.frac (7548184931250000000) (239209964258636520797) := rfl
  have hInt2 : 0 < (239209964258636520797 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34694696462 : Int)-1) * 239209964258636520797 < (7548184931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112909163618971200582 rfl
  have hInt4 : (7548184931250000000 : Int) * 1099511627776 ≤ (34694696462 : Int) * 239209964258636520797 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126300800639665320214 rfl
  have hBridge5 : (rup q11EdgeS000G027082P05AtanRatio) = N3.frac (34694696462) 1099511627776 := root129_rup_cert (34694696462 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P05AtanUp = N3.frac (17347348231) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34694696462 : Int) * 549755813888 = (17347348231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P05AtanRatio) = q11EdgeS000G027082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P05AtanH0 : Rat := ((8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G027082P05AtanH1 : Rat := ((2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G027082P05AtanH2 : Rat := ((1223554865133088453207880560083157238909059240601481880847707095196478041693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G027082P05AtanH3 : Rat := ((144576702166262948377412587656988817836606136048815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G027082P05AtanH4 : Rat := ((13287350518098232588447247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P05AtanP1 : Rat := ((1203721962520925924521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082P05AtanP2 : Rat := ((1448946563055229396113527879242058589079441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082P05AtanP3 : Rat := ((1744128800468791270990921749097125872534734309646698637238872761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082P05AtanP4 : Rat := ((2099446142589561856353573843059984643794858988530704882377707359018407673743808872481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082P05AtanP5 : Rat := ((2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082P05AtanP6 : Rat := ((3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082P05AtanH6_exact : hsum (-q11EdgeS000G027082P05AtanDown ^ 2) 6 0 = q11EdgeS000G027082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge8 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (-1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P05AtanH5_exact : hsum (-q11EdgeS000G027082P05AtanDown ^ 2) 5 1 = q11EdgeS000G027082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge8 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (-1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1203721962520925924521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH6)) = q11EdgeS000G027082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P05AtanDown ^ 2) 5 0 q11EdgeS000G027082P05AtanH6 q11EdgeS000G027082P05AtanH5 q11EdgeS000G027082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7d686a7fa81b055 : q11EdgeS000G027082P05AtanH4 = N3.frac (13287350518098232588447247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanH4_exact : hsum (-q11EdgeS000G027082P05AtanDown ^ 2) 4 2 = q11EdgeS000G027082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge8 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (-1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P05AtanH4 = N3.frac (13287350518098232588447247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7d686a7fa81b055
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1203721962520925924521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1203721962520925924521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH5) = N3.frac (-1203721962520925924521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1203721962520925924521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287350518098232588447247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH5)) = N3.frac (13287350518098232588447247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287350518098232588447247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287350518098232588447247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH5)) = q11EdgeS000G027082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P05AtanDown ^ 2) 4 1 q11EdgeS000G027082P05AtanH5 q11EdgeS000G027082P05AtanH4 q11EdgeS000G027082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fcf76447491563b : q11EdgeS000G027082P05AtanH3 = N3.frac (144576702166262948377412587656988817836606136048815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanH3_exact : hsum (-q11EdgeS000G027082P05AtanDown ^ 2) 3 3 = q11EdgeS000G027082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge8 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (-1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P05AtanH3 = N3.frac (144576702166262948377412587656988817836606136048815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fcf76447491563b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P05AtanH4 = N3.frac (13287350518098232588447247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7d686a7fa81b055
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1203721962520925924521 : Int) * (13287350518098232588447247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15994275642348646393172968846171587047312243687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH4) = N3.frac (-15994275642348646393172968846171587047312243687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15994275642348646393172968846171587047312243687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144576702166262948377412587656988817836606136048815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH4)) = N3.frac (144576702166262948377412587656988817836606136048815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144576702166262948377412587656988817836606136048815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144576702166262948377412587656988817836606136048815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH4)) = q11EdgeS000G027082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P05AtanDown ^ 2) 3 2 q11EdgeS000G027082P05AtanH4 q11EdgeS000G027082P05AtanH3 q11EdgeS000G027082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_106646320063db5e : q11EdgeS000G027082P05AtanH2 = N3.frac (1223554865133088453207880560083157238909059240601481880847707095196478041693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanH2_exact : hsum (-q11EdgeS000G027082P05AtanDown ^ 2) 2 4 = q11EdgeS000G027082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge8 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (-1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P05AtanH2 = N3.frac (1223554865133088453207880560083157238909059240601481880847707095196478041693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_106646320063db5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P05AtanH3 = N3.frac (144576702166262948377412587656988817836606136048815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fcf76447491563b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1203721962520925924521 : Int) * (144576702166262948377412587656988817836606136048815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-174030151666377438668921586337058511877419986664411426113200459861492615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH3) = N3.frac (-174030151666377438668921586337058511877419986664411426113200459861492615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-174030151666377438668921586337058511877419986664411426113200459861492615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223554865133088453207880560083157238909059240601481880847707095196478041693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH3)) = N3.frac (1223554865133088453207880560083157238909059240601481880847707095196478041693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223554865133088453207880560083157238909059240601481880847707095196478041693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223554865133088453207880560083157238909059240601481880847707095196478041693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH3)) = q11EdgeS000G027082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P05AtanDown ^ 2) 2 3 q11EdgeS000G027082P05AtanH3 q11EdgeS000G027082P05AtanH2 q11EdgeS000G027082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0986c6550ed2232 : q11EdgeS000G027082P05AtanH1 = N3.frac (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanH1_exact : hsum (-q11EdgeS000G027082P05AtanDown ^ 2) 1 5 = q11EdgeS000G027082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge8 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (-1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P05AtanH1 = N3.frac (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0986c6550ed2232
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P05AtanH2 = N3.frac (1223554865133088453207880560083157238909059240601481880847707095196478041693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_106646320063db5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1203721962520925924521 : Int) * (1223554865133088453207880560083157238909059240601481880847707095196478041693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1472819863510028073336556751840341943738377501990361188074137336734447105604852443678001609054053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH2) = N3.frac (-1472819863510028073336556751840341943738377501990361188074137336734447105604852443678001609054053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1472819863510028073336556751840341943738377501990361188074137336734447105604852443678001609054053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH2)) = N3.frac (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH2)) = q11EdgeS000G027082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P05AtanDown ^ 2) 1 4 q11EdgeS000G027082P05AtanH2 q11EdgeS000G027082P05AtanH1 q11EdgeS000G027082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d616f48c78b5486 : q11EdgeS000G027082P05AtanH0 = N3.frac (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanH0_exact : hsum (-q11EdgeS000G027082P05AtanDown ^ 2) 0 6 = q11EdgeS000G027082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge8 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (-1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P05AtanH0 = N3.frac (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d616f48c78b5486
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P05AtanH1 = N3.frac (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0986c6550ed2232
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1203721962520925924521 : Int) * (2465592206625141117092913513873992350422385345819943588100758919697929336171034982832843208802691227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2967887489735115163721927688920432980895729442631493885723341796939245802618536834600410549951983366793205546897870877267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH1) = N3.frac (-2967887489735115163721927688920432980895729442631493885723341796939245802618536834600410549951983366793205546897870877267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2967887489735115163721927688920432980895729442631493885723341796939245802618536834600410549951983366793205546897870877267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH1)) = N3.frac (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P05AtanDown ^ 2)) * q11EdgeS000G027082P05AtanH1)) = q11EdgeS000G027082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P05AtanDown ^ 2) 0 5 q11EdgeS000G027082P05AtanH1 q11EdgeS000G027082P05AtanH0 q11EdgeS000G027082P05AtanH1_exact hBridge33
theorem q11EdgeS000G027082P05AtanP0_exact : (q11EdgeS000G027082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e74398146cc6590b : q11EdgeS000G027082P05AtanP1 = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanP1_exact : (q11EdgeS000G027082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P05AtanP1 = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e74398146cc6590b
  have hBridge2 : q11EdgeS000G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge10 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1203721962520925924521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05AtanP0 * (q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1203721962520925924521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1203721962520925924521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P05AtanP0 * (q11EdgeS000G027082P05AtanDown ^ 2)) = q11EdgeS000G027082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05AtanDown ^ 2) 0 q11EdgeS000G027082P05AtanP0 q11EdgeS000G027082P05AtanP1 q11EdgeS000G027082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72a39049247ccc54 : q11EdgeS000G027082P05AtanP2 = N3.frac (1448946563055229396113527879242058589079441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanP2_exact : (q11EdgeS000G027082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P05AtanP2 = N3.frac (1448946563055229396113527879242058589079441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a39049247ccc54
  have hBridge2 : q11EdgeS000G027082P05AtanP1 = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e74398146cc6590b
  have hBridge3 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge10 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1203721962520925924521 : Int) * (1203721962520925924521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1448946563055229396113527879242058589079441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05AtanP1 * (q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (1448946563055229396113527879242058589079441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1448946563055229396113527879242058589079441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1448946563055229396113527879242058589079441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P05AtanP1 * (q11EdgeS000G027082P05AtanDown ^ 2)) = q11EdgeS000G027082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05AtanDown ^ 2) 1 q11EdgeS000G027082P05AtanP1 q11EdgeS000G027082P05AtanP2 q11EdgeS000G027082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5710b299ea16860f : q11EdgeS000G027082P05AtanP3 = N3.frac (1744128800468791270990921749097125872534734309646698637238872761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanP3_exact : (q11EdgeS000G027082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P05AtanP3 = N3.frac (1744128800468791270990921749097125872534734309646698637238872761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5710b299ea16860f
  have hBridge2 : q11EdgeS000G027082P05AtanP2 = N3.frac (1448946563055229396113527879242058589079441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a39049247ccc54
  have hBridge3 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge10 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1448946563055229396113527879242058589079441 : Int) * (1203721962520925924521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1744128800468791270990921749097125872534734309646698637238872761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05AtanP2 * (q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (1744128800468791270990921749097125872534734309646698637238872761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1744128800468791270990921749097125872534734309646698637238872761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1744128800468791270990921749097125872534734309646698637238872761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P05AtanP2 * (q11EdgeS000G027082P05AtanDown ^ 2)) = q11EdgeS000G027082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05AtanDown ^ 2) 2 q11EdgeS000G027082P05AtanP2 q11EdgeS000G027082P05AtanP3 q11EdgeS000G027082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2eed2f13f2836fc1 : q11EdgeS000G027082P05AtanP4 = N3.frac (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanP4_exact : (q11EdgeS000G027082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P05AtanP4 = N3.frac (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2eed2f13f2836fc1
  have hBridge2 : q11EdgeS000G027082P05AtanP3 = N3.frac (1744128800468791270990921749097125872534734309646698637238872761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5710b299ea16860f
  have hBridge3 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge10 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1744128800468791270990921749097125872534734309646698637238872761 : Int) * (1203721962520925924521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05AtanP3 * (q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P05AtanP3 * (q11EdgeS000G027082P05AtanDown ^ 2)) = q11EdgeS000G027082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05AtanDown ^ 2) 3 q11EdgeS000G027082P05AtanP3 q11EdgeS000G027082P05AtanP4 q11EdgeS000G027082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb8a74ab7e623353 : q11EdgeS000G027082P05AtanP5 = N3.frac (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanP5_exact : (q11EdgeS000G027082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P05AtanP5 = N3.frac (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb8a74ab7e623353
  have hBridge2 : q11EdgeS000G027082P05AtanP4 = N3.frac (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2eed2f13f2836fc1
  have hBridge3 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge10 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2099446142589561856353573843059984643794858988530704882377707359018407673743808872481 : Int) * (1203721962520925924521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05AtanP4 * (q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P05AtanP4 * (q11EdgeS000G027082P05AtanDown ^ 2)) = q11EdgeS000G027082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05AtanDown ^ 2) 4 q11EdgeS000G027082P05AtanP4 q11EdgeS000G027082P05AtanP5 q11EdgeS000G027082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c66e40d942ee9b2 : q11EdgeS000G027082P05AtanP6 = N3.frac (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanP6_exact : (q11EdgeS000G027082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P05AtanP6 = N3.frac (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c66e40d942ee9b2
  have hBridge2 : q11EdgeS000G027082P05AtanP5 = N3.frac (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb8a74ab7e623353
  have hBridge3 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34694696461 : Int) * (34694696461 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1203721962520925924521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P05AtanDown ^ 2) = (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanDown) := pow_two q11EdgeS000G027082P05AtanDown
  have hBridge10 : (q11EdgeS000G027082P05AtanDown ^ 2) = N3.frac (1203721962520925924521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2527149430964895081260800775145347251177084247416415362725857503507891845871802785838111701919087520006601 : Int) * (1203721962520925924521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P05AtanP5 * (q11EdgeS000G027082P05AtanDown ^ 2)) = N3.frac (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P05AtanP5 * (q11EdgeS000G027082P05AtanDown ^ 2)) = q11EdgeS000G027082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P05AtanDown ^ 2) 5 q11EdgeS000G027082P05AtanP5 q11EdgeS000G027082P05AtanP6 q11EdgeS000G027082P05AtanP5_exact hBridge19
def q11EdgeS000G027082P05AtanSeries : QI := ⟨((4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Rat) / (45045 * 2 ^ 520)), ((4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082P05AtanShifted : QI := ⟨((4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Rat) / (45045 * 2 ^ 520)), ((4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082P05AtanPositive : QI := ⟨((4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G027082P05AtanValue : QI := ⟨((1692425637959 : Rat) / 1099511627776), ((1692425637961 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e5a0e4eaf68259aa : q11EdgeS000G027082P05AtanSeries.lo = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c12837ca63e405b0 : q11EdgeS000G027082P05AtanSeries.hi = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanSeries_exact : atser q11EdgeS000G027082P05AtanRatio = q11EdgeS000G027082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P05AtanRatio q11EdgeS000G027082P05AtanDown q11EdgeS000G027082P05AtanUp q11EdgeS000G027082P05AtanH0 q11EdgeS000G027082P05AtanP6 q11EdgeS000G027082P05AtanSeries
    q11EdgeS000G027082P05AtanDown_exact q11EdgeS000G027082P05AtanUp_exact q11EdgeS000G027082P05AtanH0_exact q11EdgeS000G027082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P05AtanDown = N3.frac (34694696461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P05AtanUp = N3.frac (17347348231) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082P05AtanH0 = N3.frac (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d616f48c78b5486
  have hBridge7 : q11EdgeS000G027082P05AtanP6 = N3.frac (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c66e40d942ee9b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34694696461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34694696461 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34694696461 : Int) * (8944527940081403147994038003301515711571534842710627978072511328616404764485736202557120738565725602558611285338672193670573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (310327681868057877850623009562244603474196826655730616157919944394329986408946810311838116038665986278987343506514291344181535662942153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanH0) = N3.frac (310327681868057877850623009562244603474196826655730616157919944394329986408946810311838116038665986278987343506514291344181535662942153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34694696461 : Int) * (3041985272624704714067507578050626294467570114710389548501812540754656337883961610276563735666904898991129444967313709947763121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (105540755672546462824327972083283745377497548738111916308337223409805993515253903108722157071083504873851101224700353233201437649025014781 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanP6) = N3.frac (105540755672546462824327972083283745377497548738111916308337223409805993515253903108722157071083504873851101224700353233201437649025014781) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (105540755672546462824327972083283745377497548738111916308337223409805993515253903108722157071083504873851101224700353233201437649025014781 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (105540755672546462824327972083283745377497548738111916308337223409805993515253903108722157071083504873851101224700353233201437649025014781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanP6) / (13 : Rat)) = N3.frac (105540755672546462824327972083283745377497548738111916308337223409805993515253903108722157071083504873851101224700353233201437649025014781) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((310327681868057877850623009562244603474196826655730616157919944394329986408946810311838116038665986278987343506514291344181535662942153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (105540755672546462824327972083283745377497548738111916308337223409805993515253903108722157071083504873851101224700353233201437649025014781 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanH0) - ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanP6) / (13 : Rat))) = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((310327681868057877850623009562244603474196826655730616157919944394329986408946810311838116038665986278987343506514291344181535662942153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (105540755672546462824327972083283745377497548738111916308337223409805993515253903108722157071083504873851101224700353233201437649025014781 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4877120912968846970260848647582957971341968531743420360889928053920283644595349247976216282572266008176042520185031032159367640611223858672818406928182654096229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanH0) + ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanP6) / (13 : Rat))) = N3.frac (4877120912968846970260848647582957971341968531743420360889928053920283644595349247976216282572266008176042520185031032159367640611223858672818406928182654096229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17347348231 : Int) * 1099511627776 - (34694696461 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082P05AtanUp - q11EdgeS000G027082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4877120912968846970260848647582957971341968531743420360889928053920283644595349247976216282572266008176042520185031032159367640611223858672818406928182654096229 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanH0) + ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P05AtanUp - q11EdgeS000G027082P05AtanDown)) = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P05AtanSeries.lo = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a0e4eaf68259aa
  have hBridge52 : q11EdgeS000G027082P05AtanSeries.hi = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c12837ca63e405b0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanH0) - ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanP6) / (13 : Rat))) = q11EdgeS000G027082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanH0) + ((q11EdgeS000G027082P05AtanDown * q11EdgeS000G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P05AtanUp - q11EdgeS000G027082P05AtanDown)) = q11EdgeS000G027082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_564632e9ea5252d3 : q11EdgeS000G027082P05AtanShifted.lo = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5357755e11fe8c5f : q11EdgeS000G027082P05AtanShifted.hi = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanShifted_exact : atanS q11EdgeS000G027082P05AtanReduced = q11EdgeS000G027082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P05AtanReduced q11EdgeS000G027082P05AtanRatio q11EdgeS000G027082P05AtanIndex q11EdgeS000G027082P05AtanSeries q11EdgeS000G027082P05AtanShifted
    q11EdgeS000G027082P05AtanIndex_exact q11EdgeS000G027082P05AtanRatio_exact q11EdgeS000G027082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P05AtanSeries.lo = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a0e4eaf68259aa
  have hBridge5 : q11EdgeS000G027082P05AtanSeries.hi = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c12837ca63e405b0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P05AtanSeries.lo) = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P05AtanSeries.hi) = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P05AtanShifted.lo = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_564632e9ea5252d3
  have hBridge17 : q11EdgeS000G027082P05AtanShifted.hi = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5357755e11fe8c5f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P05AtanSeries.lo) = q11EdgeS000G027082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P05AtanSeries.hi) = q11EdgeS000G027082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bd49e43a2b1819c5 : q11EdgeS000G027082P05AtanPositive.lo = N3.frac (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc3b99ca31bcc212 : q11EdgeS000G027082P05AtanPositive.hi = N3.frac (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P05AtanPositive_exact : atanP q11EdgeS000G027082P05AtanMagnitude = q11EdgeS000G027082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P05AtanMagnitude q11EdgeS000G027082P05AtanReduced q11EdgeS000G027082P05AtanShifted q11EdgeS000G027082P05AtanPositive
    q11EdgeS000G027082P05AtanReduced_exact q11EdgeS000G027082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P05AtanMagnitude = N3.frac (239209964258636520797) (7548184931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt7 : (1 : Int) * 7548184931250000000 < (239209964258636520797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231661779327386520796 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P05AtanShifted.lo = N3.frac (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_564632e9ea5252d3
  have hBridge24 : q11EdgeS000G027082P05AtanShifted.hi = N3.frac (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5357755e11fe8c5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4877120913109466133709832517645542018558001707985865964226271679410734369841674117951352624930585196588537516025925436271731401939549312737291947739804495074149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P05AtanShifted.hi) = N3.frac (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4877120912968846969529451210772210983969375685206264005423870041165168064578572289746260747511556459632597971682422343383579509124050410766732444020439301663899 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P05AtanShifted.lo) = N3.frac (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P05AtanPositive.lo = N3.frac (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd49e43a2b1819c5
  have hBridge46 : q11EdgeS000G027082P05AtanPositive.hi = N3.frac (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc3b99ca31bcc212
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P05AtanShifted.hi) = q11EdgeS000G027082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P05AtanShifted.lo) = q11EdgeS000G027082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P05AtanValue_exact : atanI q11EdgeS000G027082P05AtanArgument = q11EdgeS000G027082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P05AtanArgument q11EdgeS000G027082P05AtanMagnitude q11EdgeS000G027082P05AtanPositive q11EdgeS000G027082P05AtanValue
    q11EdgeS000G027082P05AtanMagnitude_exact q11EdgeS000G027082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P05AtanArgument = N3.frac (239209964258636520797) (7548184931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7548184931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548184931249999999 rfl
  have hInt7 : (0 : Int) * 7548184931250000000 ≤ (239209964258636520797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239209964258636520797 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P05AtanPositive.lo = N3.frac (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd49e43a2b1819c5
  have hBridge10 : q11EdgeS000G027082P05AtanPositive.hi = N3.frac (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc3b99ca31bcc212
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692425637959 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2203123476153355700099346538048468479649052901603075274400484671813150816268216062548835098231000802083329622037052136924313622444426223857120234964190377920112748749737951232 rfl
  have hInt13 : (4539250896635293467611761531861883897880065302181796498478147902113340905777399121912114396614513122523048379496561481990266298224630186157201776510671175797039784086810061807 : Int) * 1099511627776 < ((1692425637959 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 745874122500278510595536059823515596582919917677121794445012521704656120912755243945502927945406253093904191693466731047890203977761926744623435541078460479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P05AtanPositive.lo) = N3.frac (1692425637959) 1099511627776 := root129_rdn_cert (1692425637959 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692425637961 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2203123507704157424140525683768603378957162380009460745567432939488471912790911070892980299182514036340738883697723445729157226341859424253697363725158704825878453218101428223 rfl
  have hInt17 : (4539250896637975565331973387433149868512943135100271751630654843355233802156460550831002943732879312081565669456993365687023284340697539216899211958230213653362902158574687249 : Int) * 1099511627776 ≤ (1692425637961 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 745874090949476786554356914103380697274810439270736323278064254029335024390060235601357726993893018836494930032795422243046600080328726348046306780110133574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G027082P05AtanPositive.hi) = N3.frac (1692425637961) 1099511627776 := root129_rup_cert (1692425637961 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P05AtanValue.lo = N3.frac (1692425637959) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G027082P05AtanValue.hi = N3.frac (1692425637961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692425637959 : Int) * 1099511627776 = (1692425637959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P05AtanPositive.lo) = q11EdgeS000G027082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692425637961 : Int) * 1099511627776 = (1692425637961 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P05AtanPositive.hi) = q11EdgeS000G027082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P05 : EV := ⟨⟨((-884162845301 : Rat) / 1099511627776), ((-884162845299 : Rat) / 1099511627776)⟩, ⟨((936645530789 : Rat) / 2199023255552), ((936645530791 : Rat) / 2199023255552)⟩, ⟨((1692425637959 : Rat) / 1099511627776), ((1692425637961 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G027082P05AtU_exact : edge q11EdgeS000G027082P05U q11EdgeS000G027082Y = q11EdgeS000G027082P05 := by
  refine q11Edge082_exact q11EdgeS000G027082P05U q11EdgeS000G027082Y q11EdgeS000G027082P05LogArgument q11EdgeS000G027082P05AtanArgument q11EdgeS000G027082P05LogValue q11EdgeS000G027082P05AtanValue q11EdgeS000G027082P05
    q11EdgeS000G027082P05LogArgument_exact q11EdgeS000G027082P05AtanArgument_exact q11EdgeS000G027082P05LogValue_exact q11EdgeS000G027082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P05U = N3.frac (239209964258636520797) (156319533497233202500) := rfl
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
  have hInt17 : 0 < (156319533497233202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156319533497233202499 rfl
  have hInt18 : (0 : Int) * 156319533497233202500 ≤ (239209964258636520797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239209964258636520797 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P05LogValue.lo = N3.frac (936645530789) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082P05LogValue.hi = N3.frac (936645530791) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936645530789 : Int) * (2199023255552 : Int) = (936645530789 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.lo) = N3.frac (936645530789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936645530791 : Int) * (2199023255552 : Int) = (936645530791 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.hi) = N3.frac (936645530791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P05AtanValue.lo = N3.frac (1692425637959) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G027082P05AtanValue.hi = N3.frac (1692425637961) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936645530789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262377724763 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262377724763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239209964258636520797 : Int) * (-1262377724763 : Int) * (343750289457455672946096865280000 : Int) = (-301973330421456121196335191396111 : Int) * 156319533497233202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.lo) - (1 : Rat))) = N3.frac (-301973330421456121196335191396111) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (1692425637959 : Int) * (2148439309109097955913105408 : Int) = (159684271221291147566484375 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.lo) = N3.frac (159684271221291147566484375) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-301973330421456121196335191396111 : Int) * 2148439309109097955913105408 + (159684271221291147566484375 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-276423847026049537585697691396111 : Int) * 343750289457455672946096865280000 * 2148439309109097955913105408 := rfl
  have hBridge57 : ((q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.lo)) = N3.frac (-276423847026049537585697691396111) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936645530791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262377724761 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262377724761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156319533497233202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (239209964258636520797 : Int) * (-1262377724761 : Int) * (343750289457455672946096865280000 : Int) = (-301973330420977701267817918354517 : Int) * 156319533497233202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.hi) - (1 : Rat))) = N3.frac (-301973330420977701267817918354517) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (1692425637961 : Int) * (2148439309109097955913105408 : Int) = (159684271221479852189765625 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.hi) = N3.frac (159684271221479852189765625) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-301973330420977701267817918354517 : Int) * 2148439309109097955913105408 + (159684271221479852189765625 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-276423847025540924917455418354517 : Int) * 343750289457455672946096865280000 * 2148439309109097955913105408 := rfl
  have hBridge77 : ((q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.hi)) = N3.frac (-276423847025540924917455418354517) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-884162845301 : Int) * 343750289457455672946096865280000 ≤ (-276423847026049537585697691396111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30607634442131844738362443300864 rfl
  have hInt80 : (-276423847026049537585697691396111 : Int) * 1099511627776 < ((-884162845301 : Int)+1) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313142655015323828207734421979135 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.lo))) = N3.frac (-884162845301) 1099511627776 := root129_rdn_cert (-884162845301 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-884162845299 : Int)-1) * 343750289457455672946096865280000 < (-276423847025540924917455418354517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246082887751232464489527071735807 rfl
  have hInt84 : (-276423847025540924917455418354517 : Int) * 1099511627776 ≤ (-884162845299 : Int) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97667401706223208456569793544192 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.hi))) = N3.frac (-884162845299) 1099511627776 := root129_rup_cert (-884162845299 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P05.g.lo = N3.frac (-884162845301) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-884162845301 : Int) * 1099511627776 = (-884162845301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.lo))) = q11EdgeS000G027082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P05.g.hi = N3.frac (-884162845299) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-884162845299 : Int) * 1099511627776 = (-884162845299 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P05AtanValue.hi))) = q11EdgeS000G027082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P05.l.lo = N3.frac (936645530789) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936645530789 : Int) * 2199023255552 = (936645530789 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.lo) = q11EdgeS000G027082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P05.l.hi = N3.frac (936645530791) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936645530791 : Int) * 2199023255552 = (936645530791 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P05LogValue.hi) = q11EdgeS000G027082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P05.a.lo = N3.frac (1692425637959) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692425637959 : Int) * 1099511627776 = (1692425637959 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G027082P05AtanValue.lo = q11EdgeS000G027082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P05.a.hi = N3.frac (1692425637961) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692425637961 : Int) * 1099511627776 = (1692425637961 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G027082P05AtanValue.hi = q11EdgeS000G027082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P05_exact : edge (q11EdgeS000G027082X - pinnedEdge 5) q11EdgeS000G027082Y = q11EdgeS000G027082P05 := by
  rw [q11EdgeS000G027082P05U_exact]
  exact q11EdgeS000G027082P05AtU_exact

end Li2Lean.P0.Q11Data
end
