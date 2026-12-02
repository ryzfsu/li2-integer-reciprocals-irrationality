/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082P02U : Rat := ((9169848934969331486621 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082P02LogArgument : Rat := ((98690531213684242252730527754982877901997641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082P02AtanArgument : Rat := ((9169848934969331486621 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082P02U_exact : q11EdgeS004G012082X - pinnedEdge 2 = q11EdgeS004G012082P02U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (16 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (9169848934969331486621 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 2) = N3.frac (9169848934969331486621) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P02U = N3.frac (9169848934969331486621) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9169848934969331486621 : Int) * 5556984104937970645000 = (9169848934969331486621 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 2) = q11EdgeS004G012082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P02LogArgument_exact : q11EdgeS004G012082P02U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P02LogArgument := by
  have hBridge1 : q11EdgeS004G012082P02U = N3.frac (9169848934969331486621) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9169848934969331486621 : Int) * (9169848934969331486621 : Int) * (30880072342533258745447043090881716025000000 : Int) = (84086129490158182955508027754982877901997641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082P02U * q11EdgeS004G012082P02U) = N3.frac (84086129490158182955508027754982877901997641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02U ^ 2) = (q11EdgeS004G012082P02U * q11EdgeS004G012082P02U) := pow_two q11EdgeS004G012082P02U
  have hBridge8 : (q11EdgeS004G012082P02U ^ 2) = N3.frac (84086129490158182955508027754982877901997641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((84086129490158182955508027754982877901997641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (98690531213684242252730527754982877901997641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P02U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (98690531213684242252730527754982877901997641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P02LogArgument = N3.frac (98690531213684242252730527754982877901997641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98690531213684242252730527754982877901997641 : Int) * 30880072342533258745447043090881716025000000 = (98690531213684242252730527754982877901997641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082P02U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P02AtanArgument_exact : q11EdgeS004G012082P02U / q11EdgeS004G012082Y = q11EdgeS004G012082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P02U = N3.frac (9169848934969331486621) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9169848934969331486621 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (9169848934969331486621 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P02U / q11EdgeS004G012082Y) = N3.frac (9169848934969331486621) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P02AtanArgument = N3.frac (9169848934969331486621) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9169848934969331486621 : Int) * 3821570583350000000000 = (9169848934969331486621 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P02U / q11EdgeS004G012082Y) = q11EdgeS004G012082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P02LogK : Int := 2
def q11EdgeS004G012082P02LogDown : Rat := ((878490385459 : Rat) / 1099511627776)
def q11EdgeS004G012082P02LogUp : Rat := ((219622596365 : Rat) / 274877906944)
def q11EdgeS004G012082P02LogY : Rat := ((-221021242317 : Rat) / 1978002013235)
theorem q11EdgeS004G012082P02LogK_exact : logRed q11EdgeS004G012082P02LogArgument = q11EdgeS004G012082P02LogK := by
  have hBridge1 : q11EdgeS004G012082P02LogArgument = N3.frac (98690531213684242252730527754982877901997641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15412726729197959796551166459561136184412039 : Int) * 98690531213684242252730527754982877901997641 + (49257986557913402329303333364038665938081086 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P02LogArgument.num = (98690531213684242252730527754982877901997641 : Int) ∧ q11EdgeS004G012082P02LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-15412726729197959796551166459561136184412039) (49257986557913402329303333364038665938081086) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 98690531213684242252730527754982877901997641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (98690531213684242252730527754982877901997641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 98690531213684242252730527754982877901997641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98690531213684242252730527754982877901997641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (98690531213684242252730527754982877901997641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P02LogArgument / pow2z (2 : Int)) = N3.frac (98690531213684242252730527754982877901997641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (123520289370133034981788172363526864100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123520289370133034981788172363526864099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (98690531213684242252730527754982877901997641 : Int) * 3 ≤ (4 : Int) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198009563839479413168961106189158822694007077 rfl
  have hBridge42 : (q11EdgeS004G012082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (123520289370133034981788172363526864100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123520289370133034981788172363526864099999999 rfl
  have hInt45 : (2 : Int) * 123520289370133034981788172363526864100000000 ≤ (98690531213684242252730527754982877901997641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49031014900786656794615238537894905505992923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 98690531213684242252730527754982877901997641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G012082P02LogDown_exact : rdn (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK) = q11EdgeS004G012082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogArgument = N3.frac (98690531213684242252730527754982877901997641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98690531213684242252730527754982877901997641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (98690531213684242252730527754982877901997641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK) = N3.frac (98690531213684242252730527754982877901997641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (123520289370133034981788172363526864100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (878490385459 : Int) * 123520289370133034981788172363526864100000000 ≤ (98690531213684242252730527754982877901997641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60707862120237167846925061123976936122076416 rfl
  have hInt18 : (98690531213684242252730527754982877901997641 : Int) * 1099511627776 < ((878490385459 : Int)+1) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62812427249895867134863111239549927977923583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK)) = N3.frac (878490385459) 1099511627776 := root129_rdn_cert (878490385459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P02LogDown = N3.frac (878490385459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (878490385459 : Int) * 1099511627776 = (878490385459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK)) = q11EdgeS004G012082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P02LogUp_exact : rup (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK) = q11EdgeS004G012082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogArgument = N3.frac (98690531213684242252730527754982877901997641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123520289370133034981788172363526864100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98690531213684242252730527754982877901997641 : Int) * 1 * (123520289370133034981788172363526864100000000 : Int) = (98690531213684242252730527754982877901997641 : Int) * 30880072342533258745447043090881716025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK) = N3.frac (98690531213684242252730527754982877901997641) (123520289370133034981788172363526864100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (123520289370133034981788172363526864100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((878490385460 : Int)-1) * 123520289370133034981788172363526864100000000 < (98690531213684242252730527754982877901997641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60707862120237167846925061123976936122076415 rfl
  have hInt18 : (98690531213684242252730527754982877901997641 : Int) * 1099511627776 ≤ (878490385460 : Int) * 123520289370133034981788172363526864100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62812427249895867134863111239549927977923584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK)) = N3.frac (878490385460) 1099511627776 := root129_rup_cert (878490385460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P02LogUp = N3.frac (219622596365) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (878490385460 : Int) * 274877906944 = (219622596365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P02LogArgument / pow2z q11EdgeS004G012082P02LogK)) = q11EdgeS004G012082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P02LogY_exact : logCoordinate q11EdgeS004G012082P02LogDown = q11EdgeS004G012082P02LogY := by
  have hBridge1 : q11EdgeS004G012082P02LogDown = N3.frac (878490385459) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((878490385459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-221021242317 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P02LogDown - (1 : Rat)) = N3.frac (-221021242317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((878490385459 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1978002013235 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P02LogDown + (1 : Rat)) = N3.frac (1978002013235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-221021242317 : Int) * 1099511627776 * (1978002013235 : Int) = (-221021242317 : Int) * 1099511627776 * (1978002013235 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P02LogDown - (1 : Rat)) / (q11EdgeS004G012082P02LogDown + (1 : Rat))) = N3.frac (-221021242317) (1978002013235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P02LogDown = ((q11EdgeS004G012082P02LogDown - (1 : Rat)) / (q11EdgeS004G012082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P02LogDown = N3.frac (-221021242317) (1978002013235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt23 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-221021242317 : Int) * 1978002013235 = (-221021242317 : Int) * 1978002013235 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P02LogDown = q11EdgeS004G012082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P02LogH0 : Rat := ((70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068 : Rat) / 70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125)
def q11EdgeS004G012082P02LogH1 : Rat := ((18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061 : Rat) / 54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375)
def q11EdgeS004G012082P02LogH2 : Rat := ((930625172157663427278513613308447981588853754339253098445595767891775664608 : Rat) / 4611594376505806870430528019583385116535151991086928648871677821052948953125)
def q11EdgeS004G012082P02LogH3 : Rat := ((170035427191232261032702880179565721767336070315047 : Rat) / 1178684689582013198881106200173347511938686796148125)
def q11EdgeS004G012082P02LogH4 : Rat := ((43477065113976994550573876 : Rat) / 387336704471809598401357275)
def q11EdgeS004G012082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P02LogP1 : Rat := ((48850389555350031528489 : Rat) / 3912491964361713115165225)
def q11EdgeS004G012082P02LogP2 : Rat := ((2386360559709451451071561983135726345618623121 : Rat) / 15307593371194976608845535067186331323879049300625)
def q11EdgeS004G012082P02LogP3 : Rat := ((116574642961329842434446789899666890259224009257480014094307265594169 : Rat) / 59890836058516972343253610643940066448508467416713359076255556117570765625)
def q11EdgeS004G012082P02LogP4 : Rat := ((5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641 : Rat) / 234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625)
def q11EdgeS004G012082P02LogP5 : Rat := ((278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449 : Rat) / 916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625)
def q11EdgeS004G012082P02LogP6 : Rat := ((13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561 : Rat) / 3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625)
theorem q11EdgeS004G012082P02LogH6_exact : hsum (q11EdgeS004G012082P02LogY ^ 2) 6 0 = q11EdgeS004G012082P02LogH6 := by
  have hBridge1 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt2 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge6 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge8 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P02LogH5_exact : hsum (q11EdgeS004G012082P02LogY ^ 2) 5 1 = q11EdgeS004G012082P02LogH5 := by
  have hBridge1 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt2 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge6 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge8 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48850389555350031528489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3912491964361713115165225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH6)) = q11EdgeS004G012082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 5 0 q11EdgeS004G012082P02LogH6 q11EdgeS004G012082P02LogH5 q11EdgeS004G012082P02LogH6_exact hBridge32
theorem q11EdgeS004G012082P02LogH4_exact : hsum (q11EdgeS004G012082P02LogY ^ 2) 4 2 = q11EdgeS004G012082P02LogH4 := by
  have hBridge1 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt2 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge6 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge8 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogH4 = N3.frac (43477065113976994550573876) (387336704471809598401357275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43037411607978844266817475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48850389555350031528489 : Int) * (1 : Int) * (43037411607978844266817475 : Int) = (48850389555350031528489 : Int) * 3912491964361713115165225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH5) = N3.frac (48850389555350031528489) (43037411607978844266817475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43037411607978844266817475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387336704471809598401357275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43037411607978844266817475 + (48850389555350031528489 : Int) * 9) * (387336704471809598401357275 : Int) = (43477065113976994550573876 : Int) * 9 * 43037411607978844266817475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH5)) = N3.frac (43477065113976994550573876) (387336704471809598401357275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387336704471809598401357275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387336704471809598401357275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43477065113976994550573876 : Int) * 387336704471809598401357275 = (43477065113976994550573876 : Int) * 387336704471809598401357275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH5)) = q11EdgeS004G012082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 4 1 q11EdgeS004G012082P02LogH5 q11EdgeS004G012082P02LogH4 q11EdgeS004G012082P02LogH5_exact hBridge32
theorem q11EdgeS004G012082P02LogH3_exact : hsum (q11EdgeS004G012082P02LogY ^ 2) 3 3 = q11EdgeS004G012082P02LogH3 := by
  have hBridge1 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt2 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge6 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge8 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogH3 = N3.frac (170035427191232261032702880179565721767336070315047) (1178684689582013198881106200173347511938686796148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P02LogH4 = N3.frac (43477065113976994550573876) (387336704471809598401357275) := rfl
  have hInt19 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387336704471809598401357275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168383527083144742697300885739049644562669542306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48850389555350031528489 : Int) * (43477065113976994550573876 : Int) * (168383527083144742697300885739049644562669542306875 : Int) = (235985729726788333628856348645153886380932572596 : Int) * 3912491964361713115165225 * 387336704471809598401357275 := rfl
  have hBridge23 : ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH4) = N3.frac (235985729726788333628856348645153886380932572596) (168383527083144742697300885739049644562669542306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168383527083144742697300885739049644562669542306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1178684689582013198881106200173347511938686796148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168383527083144742697300885739049644562669542306875 + (235985729726788333628856348645153886380932572596 : Int) * 7) * (1178684689582013198881106200173347511938686796148125 : Int) = (170035427191232261032702880179565721767336070315047 : Int) * 7 * 168383527083144742697300885739049644562669542306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH4)) = N3.frac (170035427191232261032702880179565721767336070315047) (1178684689582013198881106200173347511938686796148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1178684689582013198881106200173347511938686796148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1178684689582013198881106200173347511938686796148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170035427191232261032702880179565721767336070315047 : Int) * 1178684689582013198881106200173347511938686796148125 = (170035427191232261032702880179565721767336070315047 : Int) * 1178684689582013198881106200173347511938686796148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH4)) = q11EdgeS004G012082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 3 2 q11EdgeS004G012082P02LogH4 q11EdgeS004G012082P02LogH3 q11EdgeS004G012082P02LogH4_exact hBridge32
theorem q11EdgeS004G012082P02LogH2_exact : hsum (q11EdgeS004G012082P02LogY ^ 2) 2 4 = q11EdgeS004G012082P02LogH2 := by
  have hBridge1 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt2 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge6 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge8 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogH2 = N3.frac (930625172157663427278513613308447981588853754339253098445595767891775664608) (4611594376505806870430528019583385116535151991086928648871677821052948953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P02LogH3 = N3.frac (170035427191232261032702880179565721767336070315047) (1178684689582013198881106200173347511938686796148125) := rfl
  have hInt19 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1178684689582013198881106200173347511938686796148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48850389555350031528489 : Int) * (170035427191232261032702880179565721767336070315047 : Int) * (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) = (8306296856502053192408009391770958281823356121867368671260203681185873983 : Int) * 3912491964361713115165225 * 1178684689582013198881106200173347511938686796148125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH3) = N3.frac (8306296856502053192408009391770958281823356121867368671260203681185873983) (4611594376505806870430528019583385116535151991086928648871677821052948953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4611594376505806870430528019583385116535151991086928648871677821052948953125 + (8306296856502053192408009391770958281823356121867368671260203681185873983 : Int) * 5) * (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) = (930625172157663427278513613308447981588853754339253098445595767891775664608 : Int) * 5 * 4611594376505806870430528019583385116535151991086928648871677821052948953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH3)) = N3.frac (930625172157663427278513613308447981588853754339253098445595767891775664608) (4611594376505806870430528019583385116535151991086928648871677821052948953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (930625172157663427278513613308447981588853754339253098445595767891775664608 : Int) * 4611594376505806870430528019583385116535151991086928648871677821052948953125 = (930625172157663427278513613308447981588853754339253098445595767891775664608 : Int) * 4611594376505806870430528019583385116535151991086928648871677821052948953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH3)) = q11EdgeS004G012082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 2 3 q11EdgeS004G012082P02LogH3 q11EdgeS004G012082P02LogH2 q11EdgeS004G012082P02LogH3_exact hBridge32
theorem q11EdgeS004G012082P02LogH1_exact : hsum (q11EdgeS004G012082P02LogY ^ 2) 1 5 = q11EdgeS004G012082P02LogH1 := by
  have hBridge1 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt2 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge6 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge8 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogH1 = N3.frac (18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061) (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P02LogH2 = N3.frac (930625172157663427278513613308447981588853754339253098445595767891775664608) (4611594376505806870430528019583385116535151991086928648871677821052948953125) := rfl
  have hInt19 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4611594376505806870430528019583385116535151991086928648871677821052948953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18042825940974633947699778996446828517586156913428440603725842827160146403543072901254306225155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48850389555350031528489 : Int) * (930625172157663427278513613308447981588853754339253098445595767891775664608 : Int) * (18042825940974633947699778996446828517586156913428440603725842827160146403543072901254306225155078125 : Int) = (45461402189916546452592489187033428690643324084608678897204973113872143373415214274455032061017312 : Int) * 3912491964361713115165225 * 4611594376505806870430528019583385116535151991086928648871677821052948953125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH2) = N3.frac (45461402189916546452592489187033428690643324084608678897204973113872143373415214274455032061017312) (18042825940974633947699778996446828517586156913428440603725842827160146403543072901254306225155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18042825940974633947699778996446828517586156913428440603725842827160146403543072901254306225155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18042825940974633947699778996446828517586156913428440603725842827160146403543072901254306225155078125 + (45461402189916546452592489187033428690643324084608678897204973113872143373415214274455032061017312 : Int) * 3) * (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 : Int) = (18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061 : Int) * 3 * 18042825940974633947699778996446828517586156913428440603725842827160146403543072901254306225155078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH2)) = N3.frac (18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061) (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061 : Int) * 54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 = (18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061 : Int) * 54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH2)) = q11EdgeS004G012082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 1 4 q11EdgeS004G012082P02LogH2 q11EdgeS004G012082P02LogH1 q11EdgeS004G012082P02LogH2_exact hBridge32
theorem q11EdgeS004G012082P02LogH0_exact : hsum (q11EdgeS004G012082P02LogY ^ 2) 0 6 = q11EdgeS004G012082P02LogH0 := by
  have hBridge1 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt2 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge6 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge8 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P02LogH0 = N3.frac (70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068) (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P02LogH1 = N3.frac (18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061) (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375) := rfl
  have hInt19 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48850389555350031528489 : Int) * (18179210147544383587057556464007928803658086885682266640417457746501762833663318544077671321338130061 : Int) * (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) = (296020499172038487198259196423380246584838923608591668888971616113703643532907121376549941825938280922149886267016302935943 : Int) * 3912491964361713115165225 * 54128477822923901843099336989340485552758470740285321811177528481480439210629218703762918675465234375 := rfl
  have hBridge23 : ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH1) = N3.frac (296020499172038487198259196423380246584838923608591668888971616113703643532907121376549941825938280922149886267016302935943) (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 + (296020499172038487198259196423380246584838923608591668888971616113703643532907121376549941825938280922149886267016302935943 : Int) * 1) * (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) = (70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068 : Int) * 1 * 70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH1)) = N3.frac (70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068) (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068 : Int) * 70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 = (70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068 : Int) * 70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P02LogY ^ 2) * q11EdgeS004G012082P02LogH1)) = q11EdgeS004G012082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 0 5 q11EdgeS004G012082P02LogH1 q11EdgeS004G012082P02LogH0 q11EdgeS004G012082P02LogH1_exact hBridge32
theorem q11EdgeS004G012082P02LogP0_exact : (q11EdgeS004G012082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P02LogP0 := by
  have hBridge1 : q11EdgeS004G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P02LogP1_exact : (q11EdgeS004G012082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P02LogP1 := by
  have hBridge1 : q11EdgeS004G012082P02LogP1 = N3.frac (48850389555350031528489) (3912491964361713115165225) := rfl
  have hBridge2 : q11EdgeS004G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt4 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge8 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge10 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (48850389555350031528489 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1 * 3912491964361713115165225 := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogP0 * (q11EdgeS004G012082P02LogY ^ 2)) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48850389555350031528489 : Int) * 3912491964361713115165225 = (48850389555350031528489 : Int) * 3912491964361713115165225 := rfl
  have hBridge19 : (q11EdgeS004G012082P02LogP0 * (q11EdgeS004G012082P02LogY ^ 2)) = q11EdgeS004G012082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 0 q11EdgeS004G012082P02LogP0 q11EdgeS004G012082P02LogP1 q11EdgeS004G012082P02LogP0_exact hBridge19
theorem q11EdgeS004G012082P02LogP2_exact : (q11EdgeS004G012082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P02LogP2 := by
  have hBridge1 : q11EdgeS004G012082P02LogP2 = N3.frac (2386360559709451451071561983135726345618623121) (15307593371194976608845535067186331323879049300625) := rfl
  have hBridge2 : q11EdgeS004G012082P02LogP1 = N3.frac (48850389555350031528489) (3912491964361713115165225) := rfl
  have hBridge3 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt4 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge8 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge10 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge9.trans hBridge8
  have hInt11 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15307593371194976608845535067186331323879049300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48850389555350031528489 : Int) * (48850389555350031528489 : Int) * (15307593371194976608845535067186331323879049300625 : Int) = (2386360559709451451071561983135726345618623121 : Int) * 3912491964361713115165225 * 3912491964361713115165225 := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogP1 * (q11EdgeS004G012082P02LogY ^ 2)) = N3.frac (2386360559709451451071561983135726345618623121) (15307593371194976608845535067186331323879049300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15307593371194976608845535067186331323879049300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15307593371194976608845535067186331323879049300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2386360559709451451071561983135726345618623121 : Int) * 15307593371194976608845535067186331323879049300625 = (2386360559709451451071561983135726345618623121 : Int) * 15307593371194976608845535067186331323879049300625 := rfl
  have hBridge19 : (q11EdgeS004G012082P02LogP1 * (q11EdgeS004G012082P02LogY ^ 2)) = q11EdgeS004G012082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 1 q11EdgeS004G012082P02LogP1 q11EdgeS004G012082P02LogP2 q11EdgeS004G012082P02LogP1_exact hBridge19
theorem q11EdgeS004G012082P02LogP3_exact : (q11EdgeS004G012082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P02LogP3 := by
  have hBridge1 : q11EdgeS004G012082P02LogP3 = N3.frac (116574642961329842434446789899666890259224009257480014094307265594169) (59890836058516972343253610643940066448508467416713359076255556117570765625) := rfl
  have hBridge2 : q11EdgeS004G012082P02LogP2 = N3.frac (2386360559709451451071561983135726345618623121) (15307593371194976608845535067186331323879049300625) := rfl
  have hBridge3 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt4 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge8 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge10 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge9.trans hBridge8
  have hInt11 : (15307593371194976608845535067186331323879049300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59890836058516972343253610643940066448508467416713359076255556117570765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2386360559709451451071561983135726345618623121 : Int) * (48850389555350031528489 : Int) * (59890836058516972343253610643940066448508467416713359076255556117570765625 : Int) = (116574642961329842434446789899666890259224009257480014094307265594169 : Int) * 15307593371194976608845535067186331323879049300625 * 3912491964361713115165225 := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogP2 * (q11EdgeS004G012082P02LogY ^ 2)) = N3.frac (116574642961329842434446789899666890259224009257480014094307265594169) (59890836058516972343253610643940066448508467416713359076255556117570765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59890836058516972343253610643940066448508467416713359076255556117570765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59890836058516972343253610643940066448508467416713359076255556117570765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116574642961329842434446789899666890259224009257480014094307265594169 : Int) * 59890836058516972343253610643940066448508467416713359076255556117570765625 = (116574642961329842434446789899666890259224009257480014094307265594169 : Int) * 59890836058516972343253610643940066448508467416713359076255556117570765625 := rfl
  have hBridge19 : (q11EdgeS004G012082P02LogP2 * (q11EdgeS004G012082P02LogY ^ 2)) = q11EdgeS004G012082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 2 q11EdgeS004G012082P02LogP2 q11EdgeS004G012082P02LogP3 q11EdgeS004G012082P02LogP2_exact hBridge19
theorem q11EdgeS004G012082P02LogP4_exact : (q11EdgeS004G012082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P02LogP4 := by
  have hBridge1 : q11EdgeS004G012082P02LogP4 = N3.frac (5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641) (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625) := rfl
  have hBridge2 : q11EdgeS004G012082P02LogP3 = N3.frac (116574642961329842434446789899666890259224009257480014094307265594169) (59890836058516972343253610643940066448508467416713359076255556117570765625) := rfl
  have hBridge3 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt4 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge8 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge10 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge9.trans hBridge8
  have hInt11 : (59890836058516972343253610643940066448508467416713359076255556117570765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116574642961329842434446789899666890259224009257480014094307265594169 : Int) * (48850389555350031528489 : Int) * (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 : Int) = (5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641 : Int) * 59890836058516972343253610643940066448508467416713359076255556117570765625 * 3912491964361713115165225 := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogP3 * (q11EdgeS004G012082P02LogY ^ 2)) = N3.frac (5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641) (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641 : Int) * 234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 = (5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641 : Int) * 234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 := rfl
  have hBridge19 : (q11EdgeS004G012082P02LogP3 * (q11EdgeS004G012082P02LogY ^ 2)) = q11EdgeS004G012082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 3 q11EdgeS004G012082P02LogP3 q11EdgeS004G012082P02LogP4 q11EdgeS004G012082P02LogP3_exact hBridge19
theorem q11EdgeS004G012082P02LogP5_exact : (q11EdgeS004G012082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P02LogP5 := by
  have hBridge1 : q11EdgeS004G012082P02LogP5 = N3.frac (278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449) (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625) := rfl
  have hBridge2 : q11EdgeS004G012082P02LogP4 = N3.frac (5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641) (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625) := rfl
  have hBridge3 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt4 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge8 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge10 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge9.trans hBridge8
  have hInt11 : (234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5694716720936806404228308967585385896552247632786206591525242847431803821674340055835780641 : Int) * (48850389555350031528489 : Int) * (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 : Int) = (278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449 : Int) * 234322414817852388931165960992815954773846193680888839009426530222859044201858089626679301625390625 * 3912491964361713115165225 := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogP4 * (q11EdgeS004G012082P02LogY ^ 2)) = N3.frac (278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449) (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449 : Int) * 916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 = (278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449 : Int) * 916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 := rfl
  have hBridge19 : (q11EdgeS004G012082P02LogP4 * (q11EdgeS004G012082P02LogY ^ 2)) = q11EdgeS004G012082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 4 q11EdgeS004G012082P02LogP4 q11EdgeS004G012082P02LogP5 q11EdgeS004G012082P02LogP4_exact hBridge19
theorem q11EdgeS004G012082P02LogP6_exact : (q11EdgeS004G012082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P02LogP6 := by
  have hBridge1 : q11EdgeS004G012082P02LogP6 = N3.frac (13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561) (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625) := rfl
  have hBridge2 : q11EdgeS004G012082P02LogP5 = N3.frac (278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449) (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625) := rfl
  have hBridge3 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hInt4 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge8 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge10 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge9.trans hBridge8
  have hInt11 : (916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278189130225128547782313068639096287752027886453421868900869462596008755612842732995009396257312160657145746181449 : Int) * (48850389555350031528489 : Int) * (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 : Int) = (13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561 : Int) * 916784565044679486048192837733493106077492517676450206376387375023097182580375057073023191579540318828950193671602041015625 * 3912491964361713115165225 := rfl
  have hBridge15 : (q11EdgeS004G012082P02LogP5 * (q11EdgeS004G012082P02LogY ^ 2)) = N3.frac (13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561) (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561 : Int) * 3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 = (13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561 : Int) * 3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 := rfl
  have hBridge19 : (q11EdgeS004G012082P02LogP5 * (q11EdgeS004G012082P02LogY ^ 2)) = q11EdgeS004G012082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02LogY ^ 2) 5 q11EdgeS004G012082P02LogP5 q11EdgeS004G012082P02LogP6 q11EdgeS004G012082P02LogP5_exact hBridge19
def q11EdgeS004G012082P02LogPositive : QI := ⟨((319374575987 : Rat) / 274877906944), ((79843643997 : Rat) / 68719476736)⟩
theorem q11EdgeS004G012082P02LogPositive_exact : logPos q11EdgeS004G012082P02LogArgument q11EdgeS004G012082P02LogK = q11EdgeS004G012082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P02LogArgument q11EdgeS004G012082P02LogK q11EdgeS004G012082P02LogDown q11EdgeS004G012082P02LogUp q11EdgeS004G012082P02LogY q11EdgeS004G012082P02LogH0 q11EdgeS004G012082P02LogP6 q11EdgeS004G012082P02LogPositive
    q11EdgeS004G012082P02LogDown_exact q11EdgeS004G012082P02LogUp_exact q11EdgeS004G012082P02LogY_exact q11EdgeS004G012082P02LogH0_exact q11EdgeS004G012082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P02LogDown = N3.frac (878490385459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P02LogUp = N3.frac (219622596365) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G012082P02LogY = N3.frac (-221021242317) (1978002013235) := rfl
  have hBridge7 : q11EdgeS004G012082P02LogH0 = N3.frac (70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068) (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125) := rfl
  have hBridge8 : q11EdgeS004G012082P02LogP6 = N3.frac (13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561) (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (878490385459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878490385458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1978002013235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1978002013234 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-221021242317 : Int) * 1 < (0 : Int) * 1978002013235 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221021242316 rfl
  have hBridge16 : q11EdgeS004G012082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082P02LogY) = N3.frac (221021242317) (1978002013235) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-221021242317) (1978002013235))
  have hInt18 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-221021242317 : Int) * (70888432007612358912909107701902349414551762784695257559870799492892186702221786515999335693450542830751314798980373461139068 : Int) * (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 : Int) = (-15667849308226669967894058592778410171825248248375633220140930109931044716267766599829332371713159656850673467351789267281573931263540556 : Int) * 1978002013235 * 70592411508440320425710848505478969167966923861086665890981827876778483058688879394622785751624604549829164912713357158203125 := rfl
  have hBridge22 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0) = N3.frac (-15667849308226669967894058592778410171825248248375633220140930109931044716267766599829332371713159656850673467351789267281573931263540556) (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15667849308226669967894058592778410171825248248375633220140930109931044716267766599829332371713159656850673467351789267281573931263540556 : Int) * (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 : Int) = (-31335698616453339935788117185556820343650496496751266440281860219862089432535533199658664743426319313701346934703578534563147862527081112 : Int) * 1 * 139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) = N3.frac (-31335698616453339935788117185556820343650496496751266440281860219862089432535533199658664743426319313701346934703578534563147862527081112) (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7094919639510245255599968142090161661959817726886456596975976641389587216185080508726529121643701925913956057478174632390368461010592138120088001419832763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221021242317 : Int) * (13589647381561529375579151956244059274496600339178453749468256320094239612291705226395051077803677317121178546912565220581132028606800561 : Int) * (7094919639510245255599968142090161661959817726886456596975976641389587216185080508726529121643701925913956057478174632390368461010592138120088001419832763671875 : Int) = (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837 : Int) * 1978002013235 * 3586912243788156791076911455189245790717173029524071032903352231652809466451574477801307029994612434130633079116828916390952967983009929648681640625 := rfl
  have hBridge32 : ((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) = N3.frac (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837) (7094919639510245255599968142090161661959817726886456596975976641389587216185080508726529121643701925913956057478174632390368461010592138120088001419832763671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1978002013235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-221021242317 : Int) * (-221021242317 : Int) * (3912491964361713115165225 : Int) = (48850389555350031528489 : Int) * 1978002013235 * 1978002013235 := rfl
  have hBridge37 : (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) = N3.frac (48850389555350031528489) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082P02LogY ^ 2) = (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogY) := pow_two q11EdgeS004G012082P02LogY
  have hBridge39 : (q11EdgeS004G012082P02LogY ^ 2) = N3.frac (48850389555350031528489) (3912491964361713115165225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3912491964361713115165225 - (48850389555350031528489 : Int) * 1) * (3912491964361713115165225 : Int) = (3863641574806363083636736 : Int) * 1 * 3912491964361713115165225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2)) = N3.frac (3863641574806363083636736) (3912491964361713115165225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7094919639510245255599968142090161661959817726886456596975976641389587216185080508726529121643701925913956057478174632390368461010592138120088001419832763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3912491964361713115165225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7006334259294513111062419637733301171063880051774027439888751510959962416966816684304571527434821681554370392380634862114793307063213240604268534169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3863641574806363083636736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837 : Int) * 3912491964361713115165225 * (7006334259294513111062419637733301171063880051774027439888751510959962416966816684304571527434821681554370392380634862114793307063213240604268534169600000000000 : Int) = (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837 : Int) * 7094919639510245255599968142090161661959817726886456596975976641389587216185080508726529121643701925913956057478174632390368461010592138120088001419832763671875 * (3863641574806363083636736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))) = N3.frac (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837) (7006334259294513111062419637733301171063880051774027439888751510959962416966816684304571527434821681554370392380634862114793307063213240604268534169600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7006334259294513111062419637733301171063880051774027439888751510959962416966816684304571527434821681554370392380634862114793307063213240604268534169600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837 : Int) * (3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 : Int) = (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837 : Int) * 1 * 7006334259294513111062419637733301171063880051774027439888751510959962416966816684304571527434821681554370392380634862114793307063213240604268534169600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2)))) = N3.frac (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837) (3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G012082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G012082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((219622596365 : Int) * 1099511627776 - (878490385459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G012082P02LogUp - q11EdgeS004G012082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (878490385459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (878490385459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (878490385459 : Int) = (1 : Int) * 1099511627776 * (878490385459 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082P02LogUp - q11EdgeS004G012082P02LogDown) / q11EdgeS004G012082P02LogDown) = N3.frac (1) (878490385459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (53948773796567750955180631210546419017191876398660011287143386634391710610644488469145200761248126947968652021330888438283908464386741952652867713105920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31335698616453339935788117185556820343650496496751266440281860219862089432535533199658664743426319313701346934703578534563147862527081112 : Int) * 3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 - (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837 : Int) * 139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375) * (53948773796567750955180631210546419017191876398660011287143386634391710610644488469145200761248126947968652021330888438283908464386741952652867713105920000000000 : Int) = (-12106990795059390968636627220647897447563898345097482488931044952570093636829626153109576465420048939681625535793418443705763887064108689198769061203429018606533 : Int) * 139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 * 3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) = N3.frac (-12106990795059390968636627220647897447563898345097482488931044952570093636829626153109576465420048939681625535793418443705763887064108689198769061203429018606533) (53948773796567750955180631210546419017191876398660011287143386634391710610644488469145200761248126947968652021330888438283908464386741952652867713105920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (53948773796567750955180631210546419017191876398660011287143386634391710610644488469145200761248126947968652021330888438283908464386741952652867713105920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12106990795059390968636627220647897447563898345097482488931044952570093636829626153109576465420048939681625535793418443705763887064108689198769061203429018606533 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 53948773796567750955180631210546419017191876398660011287143386634391710610644488469145200761248126947968652021330888438283908464386741952652867713105920000000000) * (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 : Int) = (3060639165451904063026788908700068722597436849835335901415291590757565866188400462874313944836344345916340966414267447435423833852552470981717167136860132383769244188911 : Int) * 53948773796567750955180631210546419017191876398660011287143386634391710610644488469145200761248126947968652021330888438283908464386741952652867713105920000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) + ((q11EdgeS004G012082P02LogK : Rat) * L2.lo)) = N3.frac (3060639165451904063026788908700068722597436849835335901415291590757565866188400462874313944836344345916340966414267447435423833852552470981717167136860132383769244188911) (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31335698616453339935788117185556820343650496496751266440281860219862089432535533199658664743426319313701346934703578534563147862527081112 : Int) * 3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 + (3003600746922695341964993446734382806100224321758265414866600690023015649624185112532195928636838584461116456469784029830128937652873442706872539837 : Int) * 139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375) * (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 : Int) = (-60534953974834400328157041020576878247022396773347977899104451888961011677884586355505757819770286525398054536960080284232472694726703589595302795840286721897767 : Int) * 139631932082808536996904550599817491942191068269119384607175860571068084996215944102069978250117540471522829072665843505401379645068359375 * 3503167129647256555531209818866650585531940025887013719944375755479981208483408342152285763717410840777185196190317431057396653531606620302134267084800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) = N3.frac (-60534953974834400328157041020576878247022396773347977899104451888961011677884586355505757819770286525398054536960080284232472694726703589595302795840286721897767) (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (878490385459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-60534953974834400328157041020576878247022396773347977899104451888961011677884586355505757819770286525398054536960080284232472694726703589595302795840286721897767 : Int) * 878490385459 + (1 : Int) * 269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000) * (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 : Int) = (-60534953974527346462289287635498446964815782597880225368775276294153989020311008981375532788770143348444359230985733035498009818366023692031732265945886721897767 : Int) * 269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 * 878490385459 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) + ((q11EdgeS004G012082P02LogUp - q11EdgeS004G012082P02LogDown) / q11EdgeS004G012082P02LogDown)) = N3.frac (-60534953974527346462289287635498446964815782597880225368775276294153989020311008981375532788770143348444359230985733035498009818366023692031732265945886721897767) (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60534953974527346462289287635498446964815782597880225368775276294153989020311008981375532788770143348444359230985733035498009818366023692031732265945886721897767 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000) * (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 : Int) = (3060639165459419769876723832583923388442705555301279761435329356701736562250007451648886861285919992739145853675926045604471647692082047528054590229781282683197239082769 : Int) * 269743868982838754775903156052732095085959381993300056435716933171958553053222442345726003806240634739843260106654442191419542321933709763264338565529600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) + ((q11EdgeS004G012082P02LogUp - q11EdgeS004G012082P02LogDown) / q11EdgeS004G012082P02LogDown)) + ((q11EdgeS004G012082P02LogK : Rat) * L2.hi)) = N3.frac (3060639165459419769876723832583923388442705555301279761435329356701736562250007451648886861285919992739145853675926045604471647692082047528054590229781282683197239082769) (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1277498303948 : Int) * 2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 ≤ (3060639165451904063026788908700068722597436849835335901415291590757565866188400462874313944836344345916340966414267447435423833852552470981717167136860132383769244188911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1664957799628174041483120245217944074113963942130376391290454406634149555985807463684731370636978542073409892260305160984196574196726925697701038724972800514762458791936 rfl
  have hInt115 : (3060639165451904063026788908700068722597436849835335901415291590757565866188400462874313944836344345916340966414267447435423833852552470981717167136860132383769244188911 : Int) * 1099511627776 < ((1277498303948 : Int)+1) * 2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969259670907360673125309013109517791959858147647944472339593768873258188674567949847749135283340156557871944718742126041384893790906958709177267579027199485237541208063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) + ((q11EdgeS004G012082P02LogK : Rat) * L2.lo))) = N3.frac (1277498303948) 1099511627776 := root129_rdn_cert (1277498303948 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1277498303952 : Int)-1) * 2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 < (3060639165459419769876723832583923388442705555301279761435329356701736562250007451648886861285919992739145853675926045604471647692082047528054590229781282683197239082769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2025912460480751416865536079179503770864739735659825810669929445208378927913108107763855915466306677293976887759218314582837332793277628320012588355397267964388383391743 rfl
  have hInt119 : (3060639165459419769876723832583923388442705555301279761435329356701736562250007451648886861285919992739145853675926045604471647692082047528054590229781282683197239082769 : Int) * 1099511627776 ≤ (1277498303952 : Int) * 2634217470535534714608429258327461866073822089778320863630048175507407744660375413532480505920318698631281836979047287025581467987633884406878306304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608305010054783297742893179147958095209082354118495052960118730299028816747267305768624590454012021337304949219828972442744135194356256086865717948602732035611616608256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) + ((q11EdgeS004G012082P02LogUp - q11EdgeS004G012082P02LogDown) / q11EdgeS004G012082P02LogDown)) + ((q11EdgeS004G012082P02LogK : Rat) * L2.hi))) = N3.frac (1277498303952) 1099511627776 := root129_rup_cert (1277498303952 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082P02LogPositive.lo = N3.frac (319374575987) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G012082P02LogPositive.hi = N3.frac (79843643997) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1277498303948 : Int) * 274877906944 = (319374575987 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) + ((q11EdgeS004G012082P02LogK : Rat) * L2.lo))) = q11EdgeS004G012082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1277498303952 : Int) * 68719476736 = (79843643997 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082P02LogY * q11EdgeS004G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P02LogY) * q11EdgeS004G012082P02LogP6) / ((1 : Rat) - (q11EdgeS004G012082P02LogY ^ 2))))) + ((q11EdgeS004G012082P02LogUp - q11EdgeS004G012082P02LogDown) / q11EdgeS004G012082P02LogDown)) + ((q11EdgeS004G012082P02LogK : Rat) * L2.hi))) = q11EdgeS004G012082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082P02LogValue : QI := ⟨((319374575987 : Rat) / 274877906944), ((79843643997 : Rat) / 68719476736)⟩
theorem q11EdgeS004G012082P02LogValue_exact : logI q11EdgeS004G012082P02LogArgument = q11EdgeS004G012082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P02LogArgument q11EdgeS004G012082P02LogK q11EdgeS004G012082P02LogPositive q11EdgeS004G012082P02LogValue q11EdgeS004G012082P02LogK_exact q11EdgeS004G012082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P02LogArgument = N3.frac (98690531213684242252730527754982877901997641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (98690531213684242252730527754982877901997641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98690531213684242252730527754982877901997640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P02LogPositive.lo = N3.frac (319374575987) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G012082P02LogPositive.hi = N3.frac (79843643997) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G012082P02LogValue.lo = N3.frac (319374575987) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G012082P02LogValue.hi = N3.frac (79843643997) (68719476736) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319374575987 : Int) * 274877906944 = (319374575987 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G012082P02LogPositive.lo = q11EdgeS004G012082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79843643997 : Int) * 68719476736 = (79843643997 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G012082P02LogPositive.hi = q11EdgeS004G012082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P02AtanMagnitude : Rat := ((9169848934969331486621 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082P02AtanReduced : Rat := ((3821570583350000000000 : Rat) / 9169848934969331486621)
def q11EdgeS004G012082P02AtanRatio : Rat := ((-1526707768269331486621 : Rat) / 22161268453288662973242)
def q11EdgeS004G012082P02AtanDown : Rat := ((-18936562081 : Rat) / 274877906944)
def q11EdgeS004G012082P02AtanUp : Rat := ((-75746248323 : Rat) / 1099511627776)
def q11EdgeS004G012082P02AtanIndex : Nat := 2
theorem q11EdgeS004G012082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P02AtanArgument = q11EdgeS004G012082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P02AtanArgument = N3.frac (9169848934969331486621) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (9169848934969331486621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9169848934969331486621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P02AtanMagnitude = N3.frac (9169848934969331486621) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9169848934969331486621 : Int) * 3821570583350000000000 = (9169848934969331486621 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082P02AtanArgument = q11EdgeS004G012082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P02AtanMagnitude = q11EdgeS004G012082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P02AtanMagnitude = N3.frac (9169848934969331486621) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (9169848934969331486621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5348278351619331486620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (9169848934969331486621 : Int) = (3821570583350000000000 : Int) * 1 * (9169848934969331486621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P02AtanMagnitude) = N3.frac (3821570583350000000000) (9169848934969331486621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P02AtanReduced = N3.frac (3821570583350000000000) (9169848934969331486621) := rfl
  have hInt14 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 9169848934969331486621 = (3821570583350000000000 : Int) * 9169848934969331486621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P02AtanMagnitude) = q11EdgeS004G012082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P02AtanIndex_exact : atIdx q11EdgeS004G012082P02AtanReduced = q11EdgeS004G012082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P02AtanReduced = N3.frac (3821570583350000000000) (9169848934969331486621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9169848934969331486621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9169848934969331486620 rfl
  have hInt12 : (1 : Int) * 9169848934969331486621 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21402715731830668513379 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9169848934969331486621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9169848934969331486620 rfl
  have hInt24 : (3 : Int) * 9169848934969331486621 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3063017861892005540137 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9169848934969331486621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9169848934969331486620 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3821570583350000000000 : Int) * 8 < (5 : Int) * 9169848934969331486621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15276680008046657433104 rfl
  have hBridge37 : q11EdgeS004G012082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G012082P02AtanIndex]
theorem q11EdgeS004G012082P02AtanRatio_exact : (q11EdgeS004G012082P02AtanReduced - (q11EdgeS004G012082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P02AtanReduced * ((q11EdgeS004G012082P02AtanIndex : Rat) / 4)) = q11EdgeS004G012082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P02AtanReduced = N3.frac (3821570583350000000000) (9169848934969331486621) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G012082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18339697869938662973242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 2 - (1 : Int) * 9169848934969331486621) * (18339697869938662973242 : Int) = (-1526707768269331486621 : Int) * 9169848934969331486621 * 2 := rfl
  have hBridge16 : (q11EdgeS004G012082P02AtanReduced - ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1526707768269331486621) (18339697869938662973242) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (9169848934969331486621 : Int) = (1910785291675000000000 : Int) * 9169848934969331486621 * 2 := rfl
  have hBridge22 : (q11EdgeS004G012082P02AtanReduced * ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1910785291675000000000) (9169848934969331486621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9169848934969331486621 + (1910785291675000000000 : Int) * 1) * (9169848934969331486621 : Int) = (11080634226644331486621 : Int) * 1 * 9169848934969331486621 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P02AtanReduced * ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11080634226644331486621) (9169848934969331486621) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18339697869938662973242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9169848934969331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22161268453288662973242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11080634226644331486621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1526707768269331486621 : Int) * 9169848934969331486621 * (22161268453288662973242 : Int) = (-1526707768269331486621 : Int) * 18339697869938662973242 * (11080634226644331486621 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P02AtanReduced - ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P02AtanReduced * ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1526707768269331486621) (22161268453288662973242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P02AtanRatio = N3.frac (-1526707768269331486621) (22161268453288662973242) := rfl
  have hInt35 : (22161268453288662973242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22161268453288662973242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1526707768269331486621 : Int) * 22161268453288662973242 = (-1526707768269331486621 : Int) * 22161268453288662973242 := rfl
  have hBridge38 : ((q11EdgeS004G012082P02AtanReduced - ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P02AtanReduced * ((q11EdgeS004G012082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P02AtanDown_exact : rdn q11EdgeS004G012082P02AtanRatio = q11EdgeS004G012082P02AtanDown := by
  have hBridge1 : q11EdgeS004G012082P02AtanRatio = N3.frac (-1526707768269331486621) (22161268453288662973242) := rfl
  have hInt2 : 0 < (22161268453288662973242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-75746248324 : Int) * 22161268453288662973242 ≤ (-1526707768269331486621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9553594791147023361512 rfl
  have hInt4 : (-1526707768269331486621 : Int) * 1099511627776 < ((-75746248324 : Int)+1) * 22161268453288662973242 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12607673662141639611729 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P02AtanRatio) = N3.frac (-75746248324) 1099511627776 := root129_rdn_cert (-75746248324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75746248324 : Int) * 274877906944 = (-18936562081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P02AtanRatio) = q11EdgeS004G012082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P02AtanUp_exact : rup q11EdgeS004G012082P02AtanRatio = q11EdgeS004G012082P02AtanUp := by
  have hBridge1 : q11EdgeS004G012082P02AtanRatio = N3.frac (-1526707768269331486621) (22161268453288662973242) := rfl
  have hInt2 : 0 < (22161268453288662973242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-75746248323 : Int)-1) * 22161268453288662973242 < (-1526707768269331486621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9553594791147023361511 rfl
  have hInt4 : (-1526707768269331486621 : Int) * 1099511627776 ≤ (-75746248323 : Int) * 22161268453288662973242 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12607673662141639611730 rfl
  have hBridge5 : (rup q11EdgeS004G012082P02AtanRatio) = N3.frac (-75746248323) 1099511627776 := root129_rup_cert (-75746248323 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P02AtanUp = N3.frac (-75746248323) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75746248323 : Int) * 1099511627776 = (-75746248323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P02AtanRatio) = q11EdgeS004G012082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P02AtanH0 : Rat := ((8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G012082P02AtanH1 : Rat := ((37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G012082P02AtanH2 : Rat := ((297922247625265350272659644154566570434661393555934345841494446422035333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G012082P02AtanH3 : Rat := ((563111907082118184911181984683466287754549772735 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G012082P02AtanH4 : Rat := ((827909160534029454155447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G012082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P02AtanP1 : Rat := ((358593383447567050561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G012082P02AtanP2 : Rat := ((128589214652373854760318340473872730414721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G012082P02AtanP3 : Rat := ((46111241557060205095171498959657714738187205424147556305708481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G012082P02AtanP4 : Rat := ((16535186124914278861150633957476292541858792591840969954399729196982845088653507841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G012082P02AtanP5 : Rat := ((5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G012082P02AtanP6 : Rat := ((2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G012082P02AtanH6_exact : hsum (-q11EdgeS004G012082P02AtanDown ^ 2) 6 0 = q11EdgeS004G012082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge8 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (-358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P02AtanH5_exact : hsum (-q11EdgeS004G012082P02AtanDown ^ 2) 5 1 = q11EdgeS004G012082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge8 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (-358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-358593383447567050561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH6)) = q11EdgeS004G012082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P02AtanDown ^ 2) 5 0 q11EdgeS004G012082P02AtanH6 q11EdgeS004G012082P02AtanH5 q11EdgeS004G012082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_40348148b1efa136 : q11EdgeS004G012082P02AtanH4 = N3.frac (827909160534029454155447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanH4_exact : hsum (-q11EdgeS004G012082P02AtanDown ^ 2) 4 2 = q11EdgeS004G012082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge8 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (-358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P02AtanH4 = N3.frac (827909160534029454155447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40348148b1efa136
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-358593383447567050561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-358593383447567050561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH5) = N3.frac (-358593383447567050561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-358593383447567050561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827909160534029454155447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH5)) = N3.frac (827909160534029454155447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827909160534029454155447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827909160534029454155447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH5)) = q11EdgeS004G012082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P02AtanDown ^ 2) 4 1 q11EdgeS004G012082P02AtanH5 q11EdgeS004G012082P02AtanH4 q11EdgeS004G012082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26da75149d17a3e2 : q11EdgeS004G012082P02AtanH3 = N3.frac (563111907082118184911181984683466287754549772735) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanH3_exact : hsum (-q11EdgeS004G012082P02AtanDown ^ 2) 3 3 = q11EdgeS004G012082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge8 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (-358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P02AtanH3 = N3.frac (563111907082118184911181984683466287754549772735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_26da75149d17a3e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P02AtanH4 = N3.frac (827909160534029454155447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40348148b1efa136
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-358593383447567050561 : Int) * (827909160534029454155447 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-296882747063132569699894174076255179002555767 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH4) = N3.frac (-296882747063132569699894174076255179002555767) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-296882747063132569699894174076255179002555767 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563111907082118184911181984683466287754549772735 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH4)) = N3.frac (563111907082118184911181984683466287754549772735) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563111907082118184911181984683466287754549772735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563111907082118184911181984683466287754549772735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH4)) = q11EdgeS004G012082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P02AtanDown ^ 2) 3 2 q11EdgeS004G012082P02AtanH4 q11EdgeS004G012082P02AtanH3 q11EdgeS004G012082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d303d31af9170724 : q11EdgeS004G012082P02AtanH2 = N3.frac (297922247625265350272659644154566570434661393555934345841494446422035333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanH2_exact : hsum (-q11EdgeS004G012082P02AtanDown ^ 2) 2 4 = q11EdgeS004G012082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge8 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (-358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P02AtanH2 = N3.frac (297922247625265350272659644154566570434661393555934345841494446422035333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d303d31af9170724
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P02AtanH3 = N3.frac (563111907082118184911181984683466287754549772735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_26da75149d17a3e2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-358593383447567050561 : Int) * (563111907082118184911181984683466287754549772735 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-201928204020188754121643826061418894925452760239104365796476804254335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH3) = N3.frac (-201928204020188754121643826061418894925452760239104365796476804254335) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-201928204020188754121643826061418894925452760239104365796476804254335 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297922247625265350272659644154566570434661393555934345841494446422035333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH3)) = N3.frac (297922247625265350272659644154566570434661393555934345841494446422035333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297922247625265350272659644154566570434661393555934345841494446422035333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297922247625265350272659644154566570434661393555934345841494446422035333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH3)) = q11EdgeS004G012082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P02AtanDown ^ 2) 2 3 q11EdgeS004G012082P02AtanH3 q11EdgeS004G012082P02AtanH2 q11EdgeS004G012082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a447b55e00a17683 : q11EdgeS004G012082P02AtanH1 = N3.frac (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanH1_exact : hsum (-q11EdgeS004G012082P02AtanDown ^ 2) 1 5 = q11EdgeS004G012082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge8 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (-358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P02AtanH1 = N3.frac (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a447b55e00a17683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P02AtanH2 = N3.frac (297922247625265350272659644154566570434661393555934345841494446422035333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d303d31af9170724
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-358593383447567050561 : Int) * (297922247625265350272659644154566570434661393555934345841494446422035333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-106832946780247799893096893411487035482144173903487360477757062265026500799573332429339471813 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH2) = N3.frac (-106832946780247799893096893411487035482144173903487360477757062265026500799573332429339471813) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-106832946780247799893096893411487035482144173903487360477757062265026500799573332429339471813 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH2)) = N3.frac (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH2)) = q11EdgeS004G012082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P02AtanDown ^ 2) 1 4 q11EdgeS004G012082P02AtanH2 q11EdgeS004G012082P02AtanH1 q11EdgeS004G012082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee3344642e63532c : q11EdgeS004G012082P02AtanH0 = N3.frac (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanH0_exact : hsum (-q11EdgeS004G012082P02AtanDown ^ 2) 0 6 = q11EdgeS004G012082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge8 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (-358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P02AtanH0 = N3.frac (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ee3344642e63532c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P02AtanH1 = N3.frac (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a447b55e00a17683
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-358593383447567050561 : Int) * (37537591895881055074347779428393821380748991741043014551278118441803939918826888997839844036667 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-13460732084417960594721666767868184874746525155197361355074217778468915802036690030799469829203315670200293526920187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH1) = N3.frac (-13460732084417960594721666767868184874746525155197361355074217778468915802036690030799469829203315670200293526920187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-13460732084417960594721666767868184874746525155197361355074217778468915802036690030799469829203315670200293526920187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH1)) = N3.frac (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P02AtanDown ^ 2)) * q11EdgeS004G012082P02AtanH1)) = q11EdgeS004G012082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P02AtanDown ^ 2) 0 5 q11EdgeS004G012082P02AtanH1 q11EdgeS004G012082P02AtanH0 q11EdgeS004G012082P02AtanH1_exact hBridge33
theorem q11EdgeS004G012082P02AtanP0_exact : (q11EdgeS004G012082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b74f198f440fe44 : q11EdgeS004G012082P02AtanP1 = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanP1_exact : (q11EdgeS004G012082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P02AtanP1 = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b74f198f440fe44
  have hBridge2 : q11EdgeS004G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge10 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (358593383447567050561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02AtanP0 * (q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358593383447567050561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (358593383447567050561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P02AtanP0 * (q11EdgeS004G012082P02AtanDown ^ 2)) = q11EdgeS004G012082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02AtanDown ^ 2) 0 q11EdgeS004G012082P02AtanP0 q11EdgeS004G012082P02AtanP1 q11EdgeS004G012082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23857cf2c6a5e31b : q11EdgeS004G012082P02AtanP2 = N3.frac (128589214652373854760318340473872730414721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanP2_exact : (q11EdgeS004G012082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P02AtanP2 = N3.frac (128589214652373854760318340473872730414721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_23857cf2c6a5e31b
  have hBridge2 : q11EdgeS004G012082P02AtanP1 = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b74f198f440fe44
  have hBridge3 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge10 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358593383447567050561 : Int) * (358593383447567050561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (128589214652373854760318340473872730414721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02AtanP1 * (q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (128589214652373854760318340473872730414721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128589214652373854760318340473872730414721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (128589214652373854760318340473872730414721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P02AtanP1 * (q11EdgeS004G012082P02AtanDown ^ 2)) = q11EdgeS004G012082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02AtanDown ^ 2) 1 q11EdgeS004G012082P02AtanP1 q11EdgeS004G012082P02AtanP2 q11EdgeS004G012082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3101983eb75f4ccb : q11EdgeS004G012082P02AtanP3 = N3.frac (46111241557060205095171498959657714738187205424147556305708481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanP3_exact : (q11EdgeS004G012082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P02AtanP3 = N3.frac (46111241557060205095171498959657714738187205424147556305708481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3101983eb75f4ccb
  have hBridge2 : q11EdgeS004G012082P02AtanP2 = N3.frac (128589214652373854760318340473872730414721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_23857cf2c6a5e31b
  have hBridge3 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge10 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128589214652373854760318340473872730414721 : Int) * (358593383447567050561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (46111241557060205095171498959657714738187205424147556305708481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02AtanP2 * (q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (46111241557060205095171498959657714738187205424147556305708481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46111241557060205095171498959657714738187205424147556305708481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (46111241557060205095171498959657714738187205424147556305708481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P02AtanP2 * (q11EdgeS004G012082P02AtanDown ^ 2)) = q11EdgeS004G012082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02AtanDown ^ 2) 2 q11EdgeS004G012082P02AtanP2 q11EdgeS004G012082P02AtanP3 q11EdgeS004G012082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7c58caecf8def72 : q11EdgeS004G012082P02AtanP4 = N3.frac (16535186124914278861150633957476292541858792591840969954399729196982845088653507841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanP4_exact : (q11EdgeS004G012082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P02AtanP4 = N3.frac (16535186124914278861150633957476292541858792591840969954399729196982845088653507841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e7c58caecf8def72
  have hBridge2 : q11EdgeS004G012082P02AtanP3 = N3.frac (46111241557060205095171498959657714738187205424147556305708481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3101983eb75f4ccb
  have hBridge3 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge10 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46111241557060205095171498959657714738187205424147556305708481 : Int) * (358593383447567050561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (16535186124914278861150633957476292541858792591840969954399729196982845088653507841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02AtanP3 * (q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (16535186124914278861150633957476292541858792591840969954399729196982845088653507841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16535186124914278861150633957476292541858792591840969954399729196982845088653507841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (16535186124914278861150633957476292541858792591840969954399729196982845088653507841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P02AtanP3 * (q11EdgeS004G012082P02AtanDown ^ 2)) = q11EdgeS004G012082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02AtanDown ^ 2) 3 q11EdgeS004G012082P02AtanP3 q11EdgeS004G012082P02AtanP4 q11EdgeS004G012082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_32e4a98da9cc5820 : q11EdgeS004G012082P02AtanP5 = N3.frac (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanP5_exact : (q11EdgeS004G012082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P02AtanP5 = N3.frac (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_32e4a98da9cc5820
  have hBridge2 : q11EdgeS004G012082P02AtanP4 = N3.frac (16535186124914278861150633957476292541858792591840969954399729196982845088653507841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e7c58caecf8def72
  have hBridge3 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge10 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16535186124914278861150633957476292541858792591840969954399729196982845088653507841 : Int) * (358593383447567050561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02AtanP4 * (q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P02AtanP4 * (q11EdgeS004G012082P02AtanDown ^ 2)) = q11EdgeS004G012082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02AtanDown ^ 2) 4 q11EdgeS004G012082P02AtanP4 q11EdgeS004G012082P02AtanP5 q11EdgeS004G012082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bfd45285d715265c : q11EdgeS004G012082P02AtanP6 = N3.frac (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanP6_exact : (q11EdgeS004G012082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P02AtanP6 = N3.frac (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bfd45285d715265c
  have hBridge2 : q11EdgeS004G012082P02AtanP5 = N3.frac (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_32e4a98da9cc5820
  have hBridge3 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18936562081 : Int) * (-18936562081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (358593383447567050561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P02AtanDown ^ 2) = (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanDown) := pow_two q11EdgeS004G012082P02AtanDown
  have hBridge10 : (q11EdgeS004G012082P02AtanDown ^ 2) = N3.frac (358593383447567050561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5929408338468276326230447812245561171965808891844533046824454262682057275215925247964231174282856948801 : Int) * (358593383447567050561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P02AtanP5 * (q11EdgeS004G012082P02AtanDown ^ 2)) = N3.frac (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P02AtanP5 * (q11EdgeS004G012082P02AtanDown ^ 2)) = q11EdgeS004G012082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P02AtanDown ^ 2) 5 q11EdgeS004G012082P02AtanP5 q11EdgeS004G012082P02AtanP6 q11EdgeS004G012082P02AtanP5_exact hBridge19
def q11EdgeS004G012082P02AtanSeries : QI := ⟨((-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889 : Rat) / (45045 * 2 ^ 494)), ((-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G012082P02AtanShifted : QI := ⟨((86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367 : Rat) / (4295825958251953125 * 2 ^ 494)), ((17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G012082P02AtanPositive : QI := ⟨((51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259 : Rat) / (859165191650390625 * 2 ^ 494)), ((258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G012082P02AtanValue : QI := ⟨((1292949648135 : Rat) / 1099511627776), ((1292949648137 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_20d219df3672aa36 : q11EdgeS004G012082P02AtanSeries.lo = N3.frac (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17a89bf386aea5ff : q11EdgeS004G012082P02AtanSeries.hi = N3.frac (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanSeries_exact : atser q11EdgeS004G012082P02AtanRatio = q11EdgeS004G012082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P02AtanRatio q11EdgeS004G012082P02AtanDown q11EdgeS004G012082P02AtanUp q11EdgeS004G012082P02AtanH0 q11EdgeS004G012082P02AtanP6 q11EdgeS004G012082P02AtanSeries
    q11EdgeS004G012082P02AtanDown_exact q11EdgeS004G012082P02AtanUp_exact q11EdgeS004G012082P02AtanH0_exact q11EdgeS004G012082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P02AtanDown = N3.frac (-18936562081) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G012082P02AtanUp = N3.frac (-75746248323) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P02AtanH0 = N3.frac (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ee3344642e63532c
  have hBridge7 : q11EdgeS004G012082P02AtanP6 = N3.frac (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bfd45285d715265c
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-18936562081 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18936562080 rfl
  have hBridge11 : q11EdgeS004G012082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-18936562081 : Int) * (8519536234822261443814457954919483179787834510604975932672478072578495205337827983003602565994311227791985080623899653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-161330726812040747831605176508697092590487612618625379616563257261493898201440622177846732837602174057918258033460265991348857893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanH0) = N3.frac (-161330726812040747831605176508697092590487612618625379616563257261493898201440622177846732837602174057918258033460265991348857893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082P02AtanDown) = N3.frac (18936562081) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18936562081) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18936562081 : Int) * (2126246597933556047621833950394586773909645082859051819375523963903445473196492994106671427428155788475356222702547355327361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (40263800701283830408883851012720566890481505196236823750400608194360798292983811094382550621762158255803087449796449590998937654398241 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082P02AtanDown) * q11EdgeS004G012082P02AtanP6) = N3.frac (40263800701283830408883851012720566890481505196236823750400608194360798292983811094382550621762158255803087449796449590998937654398241) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (40263800701283830408883851012720566890481505196236823750400608194360798292983811094382550621762158255803087449796449590998937654398241 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (40263800701283830408883851012720566890481505196236823750400608194360798292983811094382550621762158255803087449796449590998937654398241 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082P02AtanDown) * q11EdgeS004G012082P02AtanP6) / (13 : Rat)) = N3.frac (40263800701283830408883851012720566890481505196236823750400608194360798292983811094382550621762158255803087449796449590998937654398241) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-161330726812040747831605176508697092590487612618625379616563257261493898201440622177846732837602174057918258033460265991348857893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (40263800701283830408883851012720566890481505196236823750400608194360798292983811094382550621762158255803087449796449590998937654398241 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanH0) - (((-q11EdgeS004G012082P02AtanDown) * q11EdgeS004G012082P02AtanP6) / (13 : Rat))) = N3.frac (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-161330726812040747831605176508697092590487612618625379616563257261493898201440622177846732837602174057918258033460265991348857893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (40263800701283830408883851012720566890481505196236823750400608194360798292983811094382550621762158255803087449796449590998937654398241 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-158467465926469391168184494916985732906113427643431054340921226925819836329278214872845994846091832747226190477743124803931852260907398805694879941020759 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanH0) + (((-q11EdgeS004G012082P02AtanDown) * q11EdgeS004G012082P02AtanP6) / (13 : Rat))) = N3.frac (-158467465926469391168184494916985732906113427643431054340921226925819836329278214872845994846091832747226190477743124803931852260907398805694879941020759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-75746248323 : Int) * 274877906944 - (-18936562081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G012082P02AtanUp - q11EdgeS004G012082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-158467465926469391168184494916985732906113427643431054340921226925819836329278214872845994846091832747226190477743124803931852260907398805694879941020759 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanH0) + (((-q11EdgeS004G012082P02AtanDown) * q11EdgeS004G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P02AtanUp - q11EdgeS004G012082P02AtanDown)) = N3.frac (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082P02AtanSeries.lo = N3.frac (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20d219df3672aa36
  have hBridge53 : q11EdgeS004G012082P02AtanSeries.hi = N3.frac (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17a89bf386aea5ff
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanH0) - (((-q11EdgeS004G012082P02AtanDown) * q11EdgeS004G012082P02AtanP6) / (13 : Rat))) = q11EdgeS004G012082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082P02AtanDown * q11EdgeS004G012082P02AtanH0) + (((-q11EdgeS004G012082P02AtanDown) * q11EdgeS004G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P02AtanUp - q11EdgeS004G012082P02AtanDown)) = q11EdgeS004G012082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9d122fc6513fe444 : q11EdgeS004G012082P02AtanShifted.lo = N3.frac (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6df2fdf5bc80c312 : q11EdgeS004G012082P02AtanShifted.hi = N3.frac (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanShifted_exact : atanS q11EdgeS004G012082P02AtanReduced = q11EdgeS004G012082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P02AtanReduced q11EdgeS004G012082P02AtanRatio q11EdgeS004G012082P02AtanIndex q11EdgeS004G012082P02AtanSeries q11EdgeS004G012082P02AtanShifted
    q11EdgeS004G012082P02AtanIndex_exact q11EdgeS004G012082P02AtanRatio_exact q11EdgeS004G012082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P02AtanSeries.lo = N3.frac (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20d219df3672aa36
  have hBridge9 : q11EdgeS004G012082P02AtanSeries.hi = N3.frac (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17a89bf386aea5ff
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-158467465926469670196323354813930466471200945796959605377752236847008426605493001793178165223902716818301999289499837519327879350303064428332824920830889 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G012082P02AtanSeries.lo) = N3.frac (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-158467465924374002346687175724358898286829257131433628735022971436195533863864333481929642240893223090944495769859313745643579621866370573351779321531479 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G012082P02AtanSeries.hi) = N3.frac (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P02AtanShifted.lo = N3.frac (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d122fc6513fe444
  have hBridge21 : q11EdgeS004G012082P02AtanShifted.hi = N3.frac (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6df2fdf5bc80c312
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G012082P02AtanSeries.lo) = q11EdgeS004G012082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G012082P02AtanSeries.hi) = q11EdgeS004G012082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_99b6c7a4c1b173c5 : q11EdgeS004G012082P02AtanPositive.lo = N3.frac (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74afa8b6e11086b0 : q11EdgeS004G012082P02AtanPositive.hi = N3.frac (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P02AtanPositive_exact : atanP q11EdgeS004G012082P02AtanMagnitude = q11EdgeS004G012082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P02AtanMagnitude q11EdgeS004G012082P02AtanReduced q11EdgeS004G012082P02AtanShifted q11EdgeS004G012082P02AtanPositive
    q11EdgeS004G012082P02AtanReduced_exact q11EdgeS004G012082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P02AtanMagnitude = N3.frac (9169848934969331486621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (9169848934969331486621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5348278351619331486620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P02AtanShifted.lo = N3.frac (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d122fc6513fe444
  have hBridge24 : q11EdgeS004G012082P02AtanShifted.hi = N3.frac (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6df2fdf5bc80c312
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (17351766365493500720378692698743855752103811632723954567749124649733350107360719096066610860314101554093338110481281425749803506808660088695646194116359253025580943429 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P02AtanShifted.hi) = N3.frac (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (86758831827267645141282112150228704885904622424568577293331128335958892765725083956734926015906700134152660372181908209687212414966222413789936575259783889042851059367 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P02AtanShifted.lo) = N3.frac (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P02AtanPositive.lo = N3.frac (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99b6c7a4c1b173c5
  have hBridge46 : q11EdgeS004G012082P02AtanPositive.hi = N3.frac (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74afa8b6e11086b0
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P02AtanShifted.hi) = q11EdgeS004G012082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P02AtanShifted.lo) = q11EdgeS004G012082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P02AtanValue_exact : atanI q11EdgeS004G012082P02AtanArgument = q11EdgeS004G012082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P02AtanArgument q11EdgeS004G012082P02AtanMagnitude q11EdgeS004G012082P02AtanPositive q11EdgeS004G012082P02AtanValue
    q11EdgeS004G012082P02AtanMagnitude_exact q11EdgeS004G012082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P02AtanArgument = N3.frac (9169848934969331486621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (9169848934969331486621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9169848934969331486621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P02AtanPositive.lo = N3.frac (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99b6c7a4c1b173c5
  have hBridge10 : q11EdgeS004G012082P02AtanPositive.hi = N3.frac (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74afa8b6e11086b0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1292949648135 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6203811551779738935868949830761440610714690692823983953608446105741746862389984739793905609433796495948211126569795189741490758506403019159167668415428900630491561984 rfl
  have hInt13 : (51674504079079952139657706152726490868364783436720006092612470285542613300944632794880629574868610975466622332293768661255779587131753193839143165389457874629820643259 : Int) * 1099511627776 < ((1292949648135 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37739677026027720458688564924248926965049560349783399012157405533734775004840122247180840769470889704331290158543880225360213636641578484472657637184571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P02AtanPositive.lo) = N3.frac (1292949648135) 1099511627776 := root129_rdn_cert (1292949648135 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1292949648137 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31048317429363309899451130669076841095046459813270505812669417554867155847244978070503102186504739165629330619473390202547035370550219373768445613846193429902197260287 rfl
  have hInt17 : (258372520395599619159998469321568214701302290791526485197870952616486108849945821788988189206687615188321510501165959380347690586863685884261552832148001286824952506713 : Int) * 1099511627776 ≤ (1292949648137 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188669125459673987073336443105974996783774795399766409016159840642515453488905556864370629708018691835768175806094986872961486605189688144390680914153806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS004G012082P02AtanPositive.hi) = N3.frac (1292949648137) 1099511627776 := root129_rup_cert (1292949648137 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P02AtanValue.lo = N3.frac (1292949648135) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G012082P02AtanValue.hi = N3.frac (1292949648137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1292949648135 : Int) * 1099511627776 = (1292949648135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P02AtanPositive.lo) = q11EdgeS004G012082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1292949648137 : Int) * 1099511627776 = (1292949648137 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P02AtanPositive.hi) = q11EdgeS004G012082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P02 : EV := ⟨⟨((64421278659 : Rat) / 549755813888), ((32210639331 : Rat) / 274877906944)⟩, ⟨((319374575987 : Rat) / 549755813888), ((79843643997 : Rat) / 137438953472)⟩, ⟨((1292949648135 : Rat) / 1099511627776), ((1292949648137 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G012082P02AtU_exact : edge q11EdgeS004G012082P02U q11EdgeS004G012082Y = q11EdgeS004G012082P02 := by
  refine q11Edge082_exact q11EdgeS004G012082P02U q11EdgeS004G012082Y q11EdgeS004G012082P02LogArgument q11EdgeS004G012082P02AtanArgument q11EdgeS004G012082P02LogValue q11EdgeS004G012082P02AtanValue q11EdgeS004G012082P02
    q11EdgeS004G012082P02LogArgument_exact q11EdgeS004G012082P02AtanArgument_exact q11EdgeS004G012082P02LogValue_exact q11EdgeS004G012082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P02U = N3.frac (9169848934969331486621) (5556984104937970645000) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (5556984104937970645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5556984104937970644999 rfl
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (9169848934969331486621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9169848934969331486621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P02LogValue.lo = N3.frac (319374575987) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G012082P02LogValue.hi = N3.frac (79843643997) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319374575987 : Int) * (549755813888 : Int) = (319374575987 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.lo) = N3.frac (319374575987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79843643997 : Int) * (137438953472 : Int) = (79843643997 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.hi) = N3.frac (79843643997) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P02AtanValue.lo = N3.frac (1292949648135) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G012082P02AtanValue.hi = N3.frac (1292949648137) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319374575987 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-230381237901 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.lo) - (1 : Rat)) = N3.frac (-230381237901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3054984319372853251697027317760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9169848934969331486621 : Int) * (-230381237901 : Int) * (3054984319372853251697027317760000 : Int) = (-2112561149003401035358162599622521 : Int) * 5556984104937970645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.lo) - (1 : Rat))) = N3.frac (-2112561149003401035358162599622521) (3054984319372853251697027317760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (561577999884715671267835904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (1292949648135 : Int) * (561577999884715671267835904 : Int) = (454145068112633197569140625 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.lo) = N3.frac (454145068112633197569140625) (561577999884715671267835904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3054984319372853251697027317760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (561577999884715671267835904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3054984319372853251697027317760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2112561149003401035358162599622521 : Int) * 561577999884715671267835904 + (454145068112633197569140625 : Int) * 3054984319372853251697027317760000) * (3054984319372853251697027317760000 : Int) = (357988021529323559417962400377479 : Int) * 3054984319372853251697027317760000 * 561577999884715671267835904 := rfl
  have hBridge57 : ((q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.lo)) = N3.frac (357988021529323559417962400377479) (3054984319372853251697027317760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79843643997 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-57595309475 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.hi) - (1 : Rat)) = N3.frac (-57595309475) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (30549843193728532516970273177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9169848934969331486621 : Int) * (-57595309475 : Int) * (30549843193728532516970273177600 : Int) = (-21125611489942311864231932681359 : Int) * 5556984104937970645000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.hi) - (1 : Rat))) = N3.frac (-21125611489942311864231932681359) (30549843193728532516970273177600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (1292949648137 : Int) * (9546825998040166411553210368 : Int) = (7720466157926706766748359375 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.hi) = N3.frac (7720466157926706766748359375) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (30549843193728532516970273177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (30549843193728532516970273177600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-21125611489942311864231932681359 : Int) * 9546825998040166411553210368 + (7720466157926706766748359375 : Int) * 30549843193728532516970273177600) * (30549843193728532516970273177600 : Int) = (3579880215423149789362817318641 : Int) * 30549843193728532516970273177600 * 9546825998040166411553210368 := rfl
  have hBridge77 : ((q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.hi)) = N3.frac (3579880215423149789362817318641) (30549843193728532516970273177600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3054984319372853251697027317760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (128842557318 : Int) * 3054984319372853251697027317760000 ≤ (357988021529323559417962400377479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1628216836853171013501572773576704 rfl
  have hInt80 : (357988021529323559417962400377479 : Int) * 1099511627776 < ((128842557318 : Int)+1) * 3054984319372853251697027317760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426767482519682238195454544183295 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.lo))) = N3.frac (128842557318) 1099511627776 := root129_rdn_cert (128842557318 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (30549843193728532516970273177600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((128842557324 : Int)-1) * 30549843193728532516970273177600 < (3579880215423149789362817318641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6375120616970907696392218607615 rfl
  have hInt84 : (3579880215423149789362817318641 : Int) * 1099511627776 ≤ (128842557324 : Int) * 30549843193728532516970273177600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24174722576757624820578054569984 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.hi))) = N3.frac (128842557324) 1099511627776 := root129_rup_cert (128842557324 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P02.g.lo = N3.frac (64421278659) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (128842557318 : Int) * 549755813888 = (64421278659 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.lo))) = q11EdgeS004G012082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P02.g.hi = N3.frac (32210639331) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (128842557324 : Int) * 274877906944 = (32210639331 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P02AtanValue.hi))) = q11EdgeS004G012082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P02.l.lo = N3.frac (319374575987) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319374575987 : Int) * 549755813888 = (319374575987 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.lo) = q11EdgeS004G012082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P02.l.hi = N3.frac (79843643997) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79843643997 : Int) * 137438953472 = (79843643997 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P02LogValue.hi) = q11EdgeS004G012082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P02.a.lo = N3.frac (1292949648135) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1292949648135 : Int) * 1099511627776 = (1292949648135 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G012082P02AtanValue.lo = q11EdgeS004G012082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P02.a.hi = N3.frac (1292949648137) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1292949648137 : Int) * 1099511627776 = (1292949648137 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G012082P02AtanValue.hi = q11EdgeS004G012082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P02_exact : edge (q11EdgeS004G012082X - pinnedEdge 2) q11EdgeS004G012082Y = q11EdgeS004G012082P02 := by
  rw [q11EdgeS004G012082P02U_exact]
  exact q11EdgeS004G012082P02AtU_exact

end Li2Lean.P0.Q11Data
end
