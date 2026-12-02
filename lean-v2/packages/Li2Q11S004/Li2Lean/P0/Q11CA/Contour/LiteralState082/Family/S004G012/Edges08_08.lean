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
def q11EdgeS004G012082P08U : Rat := ((5002110856265853502871 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082P08LogArgument : Rat := ((39625514741898769418926490620140780805242641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082P08AtanArgument : Rat := ((5002110856265853502871 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082P08U_exact : q11EdgeS004G012082X - pinnedEdge 8 = q11EdgeS004G012082P08U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (40 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (5002110856265853502871 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 8) = N3.frac (5002110856265853502871) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P08U = N3.frac (5002110856265853502871) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5002110856265853502871 : Int) * 5556984104937970645000 = (5002110856265853502871 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 8) = q11EdgeS004G012082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P08LogArgument_exact : q11EdgeS004G012082P08U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P08LogArgument := by
  have hBridge1 : q11EdgeS004G012082P08U = N3.frac (5002110856265853502871) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002110856265853502871 : Int) * (5002110856265853502871 : Int) * (30880072342533258745447043090881716025000000 : Int) = (25021113018372710121703990620140780805242641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082P08U * q11EdgeS004G012082P08U) = N3.frac (25021113018372710121703990620140780805242641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08U ^ 2) = (q11EdgeS004G012082P08U * q11EdgeS004G012082P08U) := pow_two q11EdgeS004G012082P08U
  have hBridge8 : (q11EdgeS004G012082P08U ^ 2) = N3.frac (25021113018372710121703990620140780805242641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((25021113018372710121703990620140780805242641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (39625514741898769418926490620140780805242641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P08U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P08LogArgument = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39625514741898769418926490620140780805242641 : Int) * 30880072342533258745447043090881716025000000 = (39625514741898769418926490620140780805242641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082P08U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P08AtanArgument_exact : q11EdgeS004G012082P08U / q11EdgeS004G012082Y = q11EdgeS004G012082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P08U = N3.frac (5002110856265853502871) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5002110856265853502871 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (5002110856265853502871 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P08U / q11EdgeS004G012082Y) = N3.frac (5002110856265853502871) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P08AtanArgument = N3.frac (5002110856265853502871) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5002110856265853502871 : Int) * 3821570583350000000000 = (5002110856265853502871 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P08U / q11EdgeS004G012082Y) = q11EdgeS004G012082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P08LogK : Int := 0
def q11EdgeS004G012082P08LogDown : Rat := ((1410900652435 : Rat) / 1099511627776)
def q11EdgeS004G012082P08LogUp : Rat := ((352725163109 : Rat) / 274877906944)
def q11EdgeS004G012082P08LogY : Rat := ((311389024659 : Rat) / 2510412280211)
theorem q11EdgeS004G012082P08LogK_exact : logRed q11EdgeS004G012082P08LogArgument = q11EdgeS004G012082P08LogK := by
  have hBridge1 : q11EdgeS004G012082P08LogArgument = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-303500957439566675145203424135270865057039 : Int) * 39625514741898769418926490620140780805242641 + (389454452366588963255299781478725234920668 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P08LogArgument.num = (39625514741898769418926490620140780805242641 : Int) ∧ q11EdgeS004G012082P08LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-303500957439566675145203424135270865057039) (389454452366588963255299781478725234920668) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39625514741898769418926490620140780805242641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (39625514741898769418926490620140780805242641 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 39625514741898769418926490620140780805242641 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39625514741898769418926490620140780805242641 : Int) * 1 * (30880072342533258745447043090881716025000000 : Int) = (39625514741898769418926490620140780805242641 : Int) * 30880072342533258745447043090881716025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P08LogArgument / pow2z (0 : Int)) = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (39625514741898769418926490620140780805242641 : Int) * 3 ≤ (4 : Int) * 30880072342533258745447043090881716025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4643745144436726725008700503104521684272077 rfl
  have hBridge42 : (q11EdgeS004G012082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt45 : (2 : Int) * 30880072342533258745447043090881716025000000 ≤ (39625514741898769418926490620140780805242641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57116399540629790765885385678658910365727923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39625514741898769418926490620140780805242641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G012082P08LogDown_exact : rdn (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK) = q11EdgeS004G012082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogArgument = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39625514741898769418926490620140780805242641 : Int) * 1 * (30880072342533258745447043090881716025000000 : Int) = (39625514741898769418926490620140780805242641 : Int) * 30880072342533258745447043090881716025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK) = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30880072342533258745447043090881716025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1410900652435 : Int) * 30880072342533258745447043090881716025000000 ≤ (39625514741898769418926490620140780805242641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6826908177252681571613454367057469680196416 rfl
  have hInt18 : (39625514741898769418926490620140780805242641 : Int) * 1099511627776 < ((1410900652435 : Int)+1) * 30880072342533258745447043090881716025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24053164165280577173833588723824246344803583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK)) = N3.frac (1410900652435) 1099511627776 := root129_rdn_cert (1410900652435 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P08LogDown = N3.frac (1410900652435) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1410900652435 : Int) * 1099511627776 = (1410900652435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK)) = q11EdgeS004G012082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P08LogUp_exact : rup (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK) = q11EdgeS004G012082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogArgument = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39625514741898769418926490620140780805242641 : Int) * 1 * (30880072342533258745447043090881716025000000 : Int) = (39625514741898769418926490620140780805242641 : Int) * 30880072342533258745447043090881716025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK) = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (30880072342533258745447043090881716025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1410900652436 : Int)-1) * 30880072342533258745447043090881716025000000 < (39625514741898769418926490620140780805242641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6826908177252681571613454367057469680196415 rfl
  have hInt18 : (39625514741898769418926490620140780805242641 : Int) * 1099511627776 ≤ (1410900652436 : Int) * 30880072342533258745447043090881716025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24053164165280577173833588723824246344803584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK)) = N3.frac (1410900652436) 1099511627776 := root129_rup_cert (1410900652436 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P08LogUp = N3.frac (352725163109) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1410900652436 : Int) * 274877906944 = (352725163109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P08LogArgument / pow2z q11EdgeS004G012082P08LogK)) = q11EdgeS004G012082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P08LogY_exact : logCoordinate q11EdgeS004G012082P08LogDown = q11EdgeS004G012082P08LogY := by
  have hBridge1 : q11EdgeS004G012082P08LogDown = N3.frac (1410900652435) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1410900652435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (311389024659 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P08LogDown - (1 : Rat)) = N3.frac (311389024659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1410900652435 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2510412280211 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P08LogDown + (1 : Rat)) = N3.frac (2510412280211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311389024659 : Int) * 1099511627776 * (2510412280211 : Int) = (311389024659 : Int) * 1099511627776 * (2510412280211 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P08LogDown - (1 : Rat)) / (q11EdgeS004G012082P08LogDown + (1 : Rat))) = N3.frac (311389024659) (2510412280211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P08LogDown = ((q11EdgeS004G012082P08LogDown - (1 : Rat)) / (q11EdgeS004G012082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P08LogDown = N3.frac (311389024659) (2510412280211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt23 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311389024659 : Int) * 2510412280211 = (311389024659 : Int) * 2510412280211 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P08LogDown = q11EdgeS004G012082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P08LogH0 : Rat := ((3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452 : Rat) / 3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385)
def q11EdgeS004G012082P08LogH1 : Rat := ((612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321 : Rat) / 1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555)
def q11EdgeS004G012082P08LogH2 : Rat := ((19487897635271770370710653867513529757760285697278526379920033845293745357152 : Rat) / 96367597888107269398146380782076933366432953818227798417128988003211065412985)
def q11EdgeS004G012082P08LogH3 : Rat := ((442184713749788258225963957912314508651566938424231 : Rat) / 3058235518622518852597605437159233827815710208636957)
def q11EdgeS004G012082P08LogH4 : Rat := ((70196536105078865994846260 : Rat) / 623914811846785045838247579)
def q11EdgeS004G012082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P08LogP1 : Rat := ((96963124678083310066281 : Rat) / 6302169816634192382204521)
def q11EdgeS004G012082P08LogP2 : Rat := ((9401847547337528612371481034132179744613170961 : Rat) / 39717344397695050033735135547522517244359872839441)
def q11EdgeS004G012082P08LogP3 : Rat := ((911632515936820562332100795557846320150380781090210804483466494466041 : Rat) / 250305449060018881553626963070329697055670009917474801083451916891457312761)
def q11EdgeS004G012082P08LogP4 : Rat := ((88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521 : Rat) / 1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481)
def q11EdgeS004G012082P08LogP5 : Rat := ((8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401 : Rat) / 9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601)
def q11EdgeS004G012082P08LogP6 : Rat := ((831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681 : Rat) / 62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121)
theorem q11EdgeS004G012082P08LogH6_exact : hsum (q11EdgeS004G012082P08LogY ^ 2) 6 0 = q11EdgeS004G012082P08LogH6 := by
  have hBridge1 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt2 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge6 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge8 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P08LogH5_exact : hsum (q11EdgeS004G012082P08LogY ^ 2) 5 1 = q11EdgeS004G012082P08LogH5 := by
  have hBridge1 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt2 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge6 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge8 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96963124678083310066281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6302169816634192382204521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH6)) = q11EdgeS004G012082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 5 0 q11EdgeS004G012082P08LogH6 q11EdgeS004G012082P08LogH5 q11EdgeS004G012082P08LogH6_exact hBridge32
theorem q11EdgeS004G012082P08LogH4_exact : hsum (q11EdgeS004G012082P08LogY ^ 2) 4 2 = q11EdgeS004G012082P08LogH4 := by
  have hBridge1 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt2 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge6 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge8 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogH4 = N3.frac (70196536105078865994846260) (623914811846785045838247579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69323867982976116204249731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96963124678083310066281 : Int) * (1 : Int) * (69323867982976116204249731 : Int) = (96963124678083310066281 : Int) * 6302169816634192382204521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH5) = N3.frac (96963124678083310066281) (69323867982976116204249731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69323867982976116204249731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (623914811846785045838247579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69323867982976116204249731 + (96963124678083310066281 : Int) * 9) * (623914811846785045838247579 : Int) = (70196536105078865994846260 : Int) * 9 * 69323867982976116204249731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH5)) = N3.frac (70196536105078865994846260) (623914811846785045838247579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (623914811846785045838247579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (623914811846785045838247579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70196536105078865994846260 : Int) * 623914811846785045838247579 = (70196536105078865994846260 : Int) * 623914811846785045838247579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH5)) = q11EdgeS004G012082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 4 1 q11EdgeS004G012082P08LogH5 q11EdgeS004G012082P08LogH4 q11EdgeS004G012082P08LogH5_exact hBridge32
theorem q11EdgeS004G012082P08LogH3_exact : hsum (q11EdgeS004G012082P08LogY ^ 2) 3 3 = q11EdgeS004G012082P08LogH3 := by
  have hBridge1 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt2 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge6 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge8 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogH3 = N3.frac (442184713749788258225963957912314508651566938424231) (3058235518622518852597605437159233827815710208636957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P08LogH4 = N3.frac (70196536105078865994846260) (623914811846785045838247579) := rfl
  have hInt19 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (623914811846785045838247579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (436890788374645550371086491022747689687958601233851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96963124678083310066281 : Int) * (70196536105078865994846260 : Int) * (436890788374645550371086491022747689687958601233851 : Int) = (756275053591815407839638127080974137658333884340 : Int) * 6302169816634192382204521 * 623914811846785045838247579 := rfl
  have hBridge23 : ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH4) = N3.frac (756275053591815407839638127080974137658333884340) (436890788374645550371086491022747689687958601233851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (436890788374645550371086491022747689687958601233851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3058235518622518852597605437159233827815710208636957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 436890788374645550371086491022747689687958601233851 + (756275053591815407839638127080974137658333884340 : Int) * 7) * (3058235518622518852597605437159233827815710208636957 : Int) = (442184713749788258225963957912314508651566938424231 : Int) * 7 * 436890788374645550371086491022747689687958601233851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH4)) = N3.frac (442184713749788258225963957912314508651566938424231) (3058235518622518852597605437159233827815710208636957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3058235518622518852597605437159233827815710208636957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3058235518622518852597605437159233827815710208636957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (442184713749788258225963957912314508651566938424231 : Int) * 3058235518622518852597605437159233827815710208636957 = (442184713749788258225963957912314508651566938424231 : Int) * 3058235518622518852597605437159233827815710208636957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH4)) = q11EdgeS004G012082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 3 2 q11EdgeS004G012082P08LogH4 q11EdgeS004G012082P08LogH3 q11EdgeS004G012082P08LogH4_exact hBridge32
theorem q11EdgeS004G012082P08LogH2_exact : hsum (q11EdgeS004G012082P08LogY ^ 2) 2 4 = q11EdgeS004G012082P08LogH2 := by
  have hBridge1 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt2 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge6 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge8 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogH2 = N3.frac (19487897635271770370710653867513529757760285697278526379920033845293745357152) (96367597888107269398146380782076933366432953818227798417128988003211065412985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P08LogH3 = N3.frac (442184713749788258225963957912314508651566938424231) (3058235518622518852597605437159233827815710208636957) := rfl
  have hInt19 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3058235518622518852597605437159233827815710208636957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19273519577621453879629276156415386673286590763645559683425797600642213082597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96963124678083310066281 : Int) * (442184713749788258225963957912314508651566938424231 : Int) * (19273519577621453879629276156415386673286590763645559683425797600642213082597 : Int) = (42875611530063298216275542219628616894738986726593339298847248930306454911 : Int) * 6302169816634192382204521 * 3058235518622518852597605437159233827815710208636957 := rfl
  have hBridge23 : ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH3) = N3.frac (42875611530063298216275542219628616894738986726593339298847248930306454911) (19273519577621453879629276156415386673286590763645559683425797600642213082597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19273519577621453879629276156415386673286590763645559683425797600642213082597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96367597888107269398146380782076933366432953818227798417128988003211065412985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19273519577621453879629276156415386673286590763645559683425797600642213082597 + (42875611530063298216275542219628616894738986726593339298847248930306454911 : Int) * 5) * (96367597888107269398146380782076933366432953818227798417128988003211065412985 : Int) = (19487897635271770370710653867513529757760285697278526379920033845293745357152 : Int) * 5 * 19273519577621453879629276156415386673286590763645559683425797600642213082597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH3)) = N3.frac (19487897635271770370710653867513529757760285697278526379920033845293745357152) (96367597888107269398146380782076933366432953818227798417128988003211065412985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96367597888107269398146380782076933366432953818227798417128988003211065412985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96367597888107269398146380782076933366432953818227798417128988003211065412985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19487897635271770370710653867513529757760285697278526379920033845293745357152 : Int) * 96367597888107269398146380782076933366432953818227798417128988003211065412985 = (19487897635271770370710653867513529757760285697278526379920033845293745357152 : Int) * 96367597888107269398146380782076933366432953818227798417128988003211065412985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH3)) = q11EdgeS004G012082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 2 3 q11EdgeS004G012082P08LogH3 q11EdgeS004G012082P08LogH2 q11EdgeS004G012082P08LogH3_exact hBridge32
theorem q11EdgeS004G012082P08LogH1_exact : hsum (q11EdgeS004G012082P08LogY ^ 2) 1 5 = q11EdgeS004G012082P08LogH1 := by
  have hBridge1 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt2 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge6 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge8 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogH1 = N3.frac (612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321) (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P08LogH2 = N3.frac (19487897635271770370710653867513529757760285697278526379920033845293745357152) (96367597888107269398146380782076933366432953818227798417128988003211065412985) := rfl
  have hInt19 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96367597888107269398146380782076933366432953818227798417128988003211065412985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (607324966711970575043164723453247469709219718363801732110877002217095517585991128439183501189599105185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96963124678083310066281 : Int) * (19487897635271770370710653867513529757760285697278526379920033845293745357152 : Int) * (607324966711970575043164723453247469709219718363801732110877002217095517585991128439183501189599105185 : Int) = (1889607448122581578912675244771649396268349121258901193943848007745226339606244200222675069137391712 : Int) * 6302169816634192382204521 * 96367597888107269398146380782076933366432953818227798417128988003211065412985 := rfl
  have hBridge23 : ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH2) = N3.frac (1889607448122581578912675244771649396268349121258901193943848007745226339606244200222675069137391712) (607324966711970575043164723453247469709219718363801732110877002217095517585991128439183501189599105185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607324966711970575043164723453247469709219718363801732110877002217095517585991128439183501189599105185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 607324966711970575043164723453247469709219718363801732110877002217095517585991128439183501189599105185 + (1889607448122581578912675244771649396268349121258901193943848007745226339606244200222675069137391712 : Int) * 3) * (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 : Int) = (612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321 : Int) * 3 * 607324966711970575043164723453247469709219718363801732110877002217095517585991128439183501189599105185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH2)) = N3.frac (612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321) (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321 : Int) * 1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 = (612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321 : Int) * 1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH2)) = q11EdgeS004G012082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 1 4 q11EdgeS004G012082P08LogH2 q11EdgeS004G012082P08LogH1 q11EdgeS004G012082P08LogH2_exact hBridge32
theorem q11EdgeS004G012082P08LogH0_exact : hsum (q11EdgeS004G012082P08LogY ^ 2) 0 6 = q11EdgeS004G012082P08LogH0 := by
  have hBridge1 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt2 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge6 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge8 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P08LogH0 = N3.frac (3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452) (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P08LogH1 = N3.frac (612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321) (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555) := rfl
  have hInt19 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96963124678083310066281 : Int) * (612993789056338319779902749187562417898024765727578435692708546240331196604809861039851526397011280321 : Int) * (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) = (19812597731720144340054622888684200601639954664370279435676016040428182604513601998611839010776215110194688297507282393652067 : Int) * 6302169816634192382204521 * 1821974900135911725129494170359742409127659155091405196332631006651286552757973385317550503568797315555 := rfl
  have hBridge23 : ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH1) = N3.frac (19812597731720144340054622888684200601639954664370279435676016040428182604513601998611839010776215110194688297507282393652067) (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 + (19812597731720144340054622888684200601639954664370279435676016040428182604513601998611839010776215110194688297507282393652067 : Int) * 1) * (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) = (3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452 : Int) * 1 * 3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH1)) = N3.frac (3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452) (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452 : Int) * 3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 = (3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452 : Int) * 3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P08LogY ^ 2) * q11EdgeS004G012082P08LogH1)) = q11EdgeS004G012082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 0 5 q11EdgeS004G012082P08LogH1 q11EdgeS004G012082P08LogH0 q11EdgeS004G012082P08LogH1_exact hBridge32
theorem q11EdgeS004G012082P08LogP0_exact : (q11EdgeS004G012082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P08LogP0 := by
  have hBridge1 : q11EdgeS004G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P08LogP1_exact : (q11EdgeS004G012082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P08LogP1 := by
  have hBridge1 : q11EdgeS004G012082P08LogP1 = N3.frac (96963124678083310066281) (6302169816634192382204521) := rfl
  have hBridge2 : q11EdgeS004G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt4 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge8 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge10 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96963124678083310066281 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 1 * 6302169816634192382204521 := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogP0 * (q11EdgeS004G012082P08LogY ^ 2)) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96963124678083310066281 : Int) * 6302169816634192382204521 = (96963124678083310066281 : Int) * 6302169816634192382204521 := rfl
  have hBridge19 : (q11EdgeS004G012082P08LogP0 * (q11EdgeS004G012082P08LogY ^ 2)) = q11EdgeS004G012082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 0 q11EdgeS004G012082P08LogP0 q11EdgeS004G012082P08LogP1 q11EdgeS004G012082P08LogP0_exact hBridge19
theorem q11EdgeS004G012082P08LogP2_exact : (q11EdgeS004G012082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P08LogP2 := by
  have hBridge1 : q11EdgeS004G012082P08LogP2 = N3.frac (9401847547337528612371481034132179744613170961) (39717344397695050033735135547522517244359872839441) := rfl
  have hBridge2 : q11EdgeS004G012082P08LogP1 = N3.frac (96963124678083310066281) (6302169816634192382204521) := rfl
  have hBridge3 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt4 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge8 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge10 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge9.trans hBridge8
  have hInt11 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39717344397695050033735135547522517244359872839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96963124678083310066281 : Int) * (96963124678083310066281 : Int) * (39717344397695050033735135547522517244359872839441 : Int) = (9401847547337528612371481034132179744613170961 : Int) * 6302169816634192382204521 * 6302169816634192382204521 := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogP1 * (q11EdgeS004G012082P08LogY ^ 2)) = N3.frac (9401847547337528612371481034132179744613170961) (39717344397695050033735135547522517244359872839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39717344397695050033735135547522517244359872839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39717344397695050033735135547522517244359872839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9401847547337528612371481034132179744613170961 : Int) * 39717344397695050033735135547522517244359872839441 = (9401847547337528612371481034132179744613170961 : Int) * 39717344397695050033735135547522517244359872839441 := rfl
  have hBridge19 : (q11EdgeS004G012082P08LogP1 * (q11EdgeS004G012082P08LogY ^ 2)) = q11EdgeS004G012082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 1 q11EdgeS004G012082P08LogP1 q11EdgeS004G012082P08LogP2 q11EdgeS004G012082P08LogP1_exact hBridge19
theorem q11EdgeS004G012082P08LogP3_exact : (q11EdgeS004G012082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P08LogP3 := by
  have hBridge1 : q11EdgeS004G012082P08LogP3 = N3.frac (911632515936820562332100795557846320150380781090210804483466494466041) (250305449060018881553626963070329697055670009917474801083451916891457312761) := rfl
  have hBridge2 : q11EdgeS004G012082P08LogP2 = N3.frac (9401847547337528612371481034132179744613170961) (39717344397695050033735135547522517244359872839441) := rfl
  have hBridge3 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt4 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge8 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge10 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge9.trans hBridge8
  have hInt11 : (39717344397695050033735135547522517244359872839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250305449060018881553626963070329697055670009917474801083451916891457312761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9401847547337528612371481034132179744613170961 : Int) * (96963124678083310066281 : Int) * (250305449060018881553626963070329697055670009917474801083451916891457312761 : Int) = (911632515936820562332100795557846320150380781090210804483466494466041 : Int) * 39717344397695050033735135547522517244359872839441 * 6302169816634192382204521 := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogP2 * (q11EdgeS004G012082P08LogY ^ 2)) = N3.frac (911632515936820562332100795557846320150380781090210804483466494466041) (250305449060018881553626963070329697055670009917474801083451916891457312761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250305449060018881553626963070329697055670009917474801083451916891457312761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250305449060018881553626963070329697055670009917474801083451916891457312761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (911632515936820562332100795557846320150380781090210804483466494466041 : Int) * 250305449060018881553626963070329697055670009917474801083451916891457312761 = (911632515936820562332100795557846320150380781090210804483466494466041 : Int) * 250305449060018881553626963070329697055670009917474801083451916891457312761 := rfl
  have hBridge19 : (q11EdgeS004G012082P08LogP2 * (q11EdgeS004G012082P08LogY ^ 2)) = q11EdgeS004G012082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 2 q11EdgeS004G012082P08LogP2 q11EdgeS004G012082P08LogP3 q11EdgeS004G012082P08LogP2_exact hBridge19
theorem q11EdgeS004G012082P08LogP4_exact : (q11EdgeS004G012082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P08LogP4 := by
  have hBridge1 : q11EdgeS004G012082P08LogP4 = N3.frac (88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521) (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481) := rfl
  have hBridge2 : q11EdgeS004G012082P08LogP3 = N3.frac (911632515936820562332100795557846320150380781090210804483466494466041) (250305449060018881553626963070329697055670009917474801083451916891457312761) := rfl
  have hBridge3 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt4 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge8 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge10 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge9.trans hBridge8
  have hInt11 : (250305449060018881553626963070329697055670009917474801083451916891457312761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (911632515936820562332100795557846320150380781090210804483466494466041 : Int) * (96963124678083310066281 : Int) * (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 : Int) = (88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521 : Int) * 250305449060018881553626963070329697055670009917474801083451916891457312761 * 6302169816634192382204521 := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogP3 * (q11EdgeS004G012082P08LogY ^ 2)) = N3.frac (88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521) (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521 : Int) * 1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 = (88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521 : Int) * 1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 := rfl
  have hBridge19 : (q11EdgeS004G012082P08LogP3 * (q11EdgeS004G012082P08LogY ^ 2)) = q11EdgeS004G012082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 3 q11EdgeS004G012082P08LogP3 q11EdgeS004G012082P08LogP4 q11EdgeS004G012082P08LogP3_exact hBridge19
theorem q11EdgeS004G012082P08LogP5_exact : (q11EdgeS004G012082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P08LogP5 := by
  have hBridge1 : q11EdgeS004G012082P08LogP5 = N3.frac (8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401) (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601) := rfl
  have hBridge2 : q11EdgeS004G012082P08LogP4 = N3.frac (88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521) (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481) := rfl
  have hBridge3 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt4 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge8 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge10 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge9.trans hBridge8
  have hInt11 : (1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88394737303376702321648171191194732311116772393326475169193057106108110445682406595413663521 : Int) * (96963124678083310066281 : Int) * (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 : Int) = (8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401 : Int) * 1577467446005118376735492788190253168075895372373510992495784421343105240483093840101775327765192481 * 6302169816634192382204521 := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogP4 * (q11EdgeS004G012082P08LogY ^ 2)) = N3.frac (8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401) (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401 : Int) * 9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 = (8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401 : Int) * 9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 := rfl
  have hBridge19 : (q11EdgeS004G012082P08LogP4 * (q11EdgeS004G012082P08LogY ^ 2)) = q11EdgeS004G012082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 4 q11EdgeS004G012082P08LogP4 q11EdgeS004G012082P08LogP5 q11EdgeS004G012082P08LogP4_exact hBridge19
theorem q11EdgeS004G012082P08LogP6_exact : (q11EdgeS004G012082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P08LogP6 := by
  have hBridge1 : q11EdgeS004G012082P08LogP6 = N3.frac (831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681) (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121) := rfl
  have hBridge2 : q11EdgeS004G012082P08LogP5 = N3.frac (8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401) (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601) := rfl
  have hBridge3 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hInt4 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge8 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge10 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge9.trans hBridge8
  have hInt11 : (9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8571029934033736869038099577938030320582751554863480657609956360479952162768492222233366028715202975096547541835401 : Int) * (96963124678083310066281 : Int) * (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 : Int) = (831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681 : Int) * 9941467724936484652801406892676563152060800459324978466027519214918832515110281134761108178727817642004046844023744673406601 * 6302169816634192382204521 := rfl
  have hBridge15 : (q11EdgeS004G012082P08LogP5 * (q11EdgeS004G012082P08LogY ^ 2)) = N3.frac (831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681) (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681 : Int) * 62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 = (831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681 : Int) * 62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 := rfl
  have hBridge19 : (q11EdgeS004G012082P08LogP5 * (q11EdgeS004G012082P08LogY ^ 2)) = q11EdgeS004G012082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08LogY ^ 2) 5 q11EdgeS004G012082P08LogP5 q11EdgeS004G012082P08LogP6 q11EdgeS004G012082P08LogP5_exact hBridge19
def q11EdgeS004G012082P08LogPositive : QI := ⟨((274176588497 : Rat) / 1099511627776), ((137088294253 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082P08LogPositive_exact : logPos q11EdgeS004G012082P08LogArgument q11EdgeS004G012082P08LogK = q11EdgeS004G012082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P08LogArgument q11EdgeS004G012082P08LogK q11EdgeS004G012082P08LogDown q11EdgeS004G012082P08LogUp q11EdgeS004G012082P08LogY q11EdgeS004G012082P08LogH0 q11EdgeS004G012082P08LogP6 q11EdgeS004G012082P08LogPositive
    q11EdgeS004G012082P08LogDown_exact q11EdgeS004G012082P08LogUp_exact q11EdgeS004G012082P08LogY_exact q11EdgeS004G012082P08LogH0_exact q11EdgeS004G012082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P08LogDown = N3.frac (1410900652435) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P08LogUp = N3.frac (352725163109) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G012082P08LogY = N3.frac (311389024659) (2510412280211) := rfl
  have hBridge7 : q11EdgeS004G012082P08LogH0 = N3.frac (3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452) (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385) := rfl
  have hBridge8 : q11EdgeS004G012082P08LogP6 = N3.frac (831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681) (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1410900652435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1410900652434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2510412280211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2510412280210 rfl
  have hInt15 : (0 : Int) * 2510412280211 ≤ (311389024659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311389024659 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G012082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (311389024659 : Int) * (3847277671832266735668596276569161014145048131504486988856270913784178700921971838881638487820986007281752723246648981655193452 : Int) * (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 : Int) = (1198000041824197816264973960816510062952553840423792573742110001779126084505454474972418102066412482999151652299791182287746272460243332868 : Int) * 2510412280211 * 3827465074100546591328541653680476813543408176840116709420594897743750518317458236883026648810209792171558034949141699261541385 := rfl
  have hBridge21 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0) = N3.frac (1198000041824197816264973960816510062952553840423792573742110001779126084505454474972418102066412482999151652299791182287746272460243332868) (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1198000041824197816264973960816510062952553840423792573742110001779126084505454474972418102066412482999151652299791182287746272460243332868 : Int) * (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 : Int) = (2396000083648395632529947921633020125905107680847585147484220003558252169010908949944836204132824965998303304599582364575492544920486665736 : Int) * 1 * 9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) = N3.frac (2396000083648395632529947921633020125905107680847585147484220003558252169010908949944836204132824965998303304599582364575492544920486665736) (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (157284403268089986515619389078096452210814674225471005760314551991298521988054599212196837174556258100734983131178393209262718063133875365414926102147211722378531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (311389024659 : Int) * (831073844113297396562687392984034089624961944061844368983456660456848560409434163338139106241414648934065065695468069885210452877702213681 : Int) * (157284403268089986515619389078096452210814674225471005760314551991298521988054599212196837174556258100734983131178393209262718063133875365414926102147211722378531 : Int) = (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779 : Int) * 2510412280211 * 62652817829137707195119095282598889735428759331632785647997242197831785575997936265536939065055865627779750776122265381645169480929540627063373443121 := rfl
  have hBridge31 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) = N3.frac (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779) (157284403268089986515619389078096452210814674225471005760314551991298521988054599212196837174556258100734983131178393209262718063133875365414926102147211722378531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2510412280211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (311389024659 : Int) * (311389024659 : Int) * (6302169816634192382204521 : Int) = (96963124678083310066281 : Int) * 2510412280211 * 2510412280211 := rfl
  have hBridge36 : (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) = N3.frac (96963124678083310066281) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G012082P08LogY ^ 2) = (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogY) := pow_two q11EdgeS004G012082P08LogY
  have hBridge38 : (q11EdgeS004G012082P08LogY ^ 2) = N3.frac (96963124678083310066281) (6302169816634192382204521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6302169816634192382204521 - (96963124678083310066281 : Int) * 1) * (6302169816634192382204521 : Int) = (6205206691956109072138240 : Int) * 1 * 6302169816634192382204521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2)) = N3.frac (6205206691956109072138240) (6302169816634192382204521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (157284403268089986515619389078096452210814674225471005760314551991298521988054599212196837174556258100734983131178393209262718063133875365414926102147211722378531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6302169816634192382204521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (154864476854214527007004451362150070816582588642059666143025361196863436519052091990316432780901947096149661888566472165722739487156713222767061630073705217392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6205206691956109072138240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779 : Int) * 6302169816634192382204521 * (154864476854214527007004451362150070816582588642059666143025361196863436519052091990316432780901947096149661888566472165722739487156713222767061630073705217392640 : Int) = (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779 : Int) * 157284403268089986515619389078096452210814674225471005760314551991298521988054599212196837174556258100734983131178393209262718063133875365414926102147211722378531 * (6205206691956109072138240 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))) = N3.frac (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779) (154864476854214527007004451362150070816582588642059666143025361196863436519052091990316432780901947096149661888566472165722739487156713222767061630073705217392640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (154864476854214527007004451362150070816582588642059666143025361196863436519052091990316432780901947096149661888566472165722739487156713222767061630073705217392640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779 : Int) * (77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 : Int) = (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779 : Int) * 1 * 154864476854214527007004451362150070816582588642059666143025361196863436519052091990316432780901947096149661888566472165722739487156713222767061630073705217392640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2)))) = N3.frac (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779) (77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G012082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G012082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G012082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G012082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((352725163109 : Int) * 1099511627776 - (1410900652435 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G012082P08LogUp - q11EdgeS004G012082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1410900652435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1410900652435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1410900652435 : Int) = (1 : Int) * 1099511627776 * (1410900652435 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G012082P08LogUp - q11EdgeS004G012082P08LogDown) / q11EdgeS004G012082P08LogDown) = N3.frac (1) (1410900652435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2396000083648395632529947921633020125905107680847585147484220003558252169010908949944836204132824965998303304599582364575492544920486665736 : Int) * 77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 - (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779 : Int) * 9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235) * (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) = (1486767575278315548643192805181317030543687757275373887939839679677570545222522815766765509035193581874072449325567108450293663678642267992895323221310695062031481 : Int) * 9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 * 77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) = N3.frac (1486767575278315548643192805181317030543687757275373887939839679677570545222522815766765509035193581874072449325567108450293663678642267992895323221310695062031481) (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G012082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1486767575278315548643192805181317030543687757275373887939839679677570545222522815766765509035193581874072449325567108450293663678642267992895323221310695062031481 : Int) * 1 + (0 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) * (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) = (1486767575278315548643192805181317030543687757275373887939839679677570545222522815766765509035193581874072449325567108450293663678642267992895323221310695062031481 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) + ((q11EdgeS004G012082P08LogK : Rat) * L2.lo)) = N3.frac (1486767575278315548643192805181317030543687757275373887939839679677570545222522815766765509035193581874072449325567108450293663678642267992895323221310695062031481) (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2396000083648395632529947921633020125905107680847585147484220003558252169010908949944836204132824965998303304599582364575492544920486665736 : Int) * 77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 + (258787273738045485008059166453213814727523890861410234834409880806055406582761945823936831908580086923973414806956561798032933010539372127171796159779 : Int) * 9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235) * (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) = (1486767575318168788798851809872558142177482684743412567132496855842069666866655348380510848692079853987993782711859014330564974195539339676518386528895151670637447 : Int) * 9608515324100717248218527812661298477901222807849499709275917741889001117864443455623282710722716674542681423817193242660509323176393032235 * 77432238427107263503502225681075035408291294321029833071512680598431718259526045995158216390450973548074830944283236082861369743578356611383530815036852608696320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) = N3.frac (1486767575318168788798851809872558142177482684743412567132496855842069666866655348380510848692079853987993782711859014330564974195539339676518386528895151670637447) (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1410900652435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1486767575318168788798851809872558142177482684743412567132496855842069666866655348380510848692079853987993782711859014330564974195539339676518386528895151670637447 : Int) * 1410900652435 + (1 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) * (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) = (1486767575322394658528656857802541291358067305972210552993936640120218948099735609916596375834801720385558331487941926839640589986616621424869946507154771386381191 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 * 1410900652435 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) + ((q11EdgeS004G012082P08LogUp - q11EdgeS004G012082P08LogDown) / q11EdgeS004G012082P08LogDown)) = N3.frac (1486767575322394658528656857802541291358067305972210552993936640120218948099735609916596375834801720385558331487941926839640589986616621424869946507154771386381191) (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G012082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1486767575322394658528656857802541291358067305972210552993936640120218948099735609916596375834801720385558331487941926839640589986616621424869946507154771386381191 : Int) * 1 + (0 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) * (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Int) = (1486767575322394658528656857802541291358067305972210552993936640120218948099735609916596375834801720385558331487941926839640589986616621424869946507154771386381191 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) + ((q11EdgeS004G012082P08LogUp - q11EdgeS004G012082P08LogDown) / q11EdgeS004G012082P08LogDown)) + ((q11EdgeS004G012082P08LogK : Rat) * L2.hi)) = N3.frac (1486767575322394658528656857802541291358067305972210552993936640120218948099735609916596375834801720385558331487941926839640589986616621424869946507154771386381191) (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (274176588497 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 ≤ (1486767575278315548643192805181317030543687757275373887939839679677570545222522815766765509035193581874072449325567108450293663678642267992895323221310695062031481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3282784016727758282673898210254269241461894448966438627732130113494921544780137875405821862376364689343384720331745517343237600023492331210556085880163262242226176 rfl
  have hInt114 : (1486767575278315548643192805181317030543687757275373887939839679677570545222522815766765509035193581874072449325567108450293663678642267992895323221310695062031481 : Int) * 1099511627776 < ((274176588497 : Int)+1) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2679498342159501007095773167188508484976535213752858518774346292584320761203367666221360799688360273858377262378063661037087870232041127865975786877674388627390463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) + ((q11EdgeS004G012082P08LogK : Rat) * L2.lo))) = N3.frac (274176588497) 1099511627776 := root129_rdn_cert (274176588497 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((274176588506 : Int)-1) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 < (1486767575322394658528656857802541291358067305972210552993936640120218948099735609916596375834801720385558331487941926839640589986616621424869946507154771386381191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4050019006713437383212533764672876405097598282841505529710545804831864250525839932314540539559680952525348167756489572763833069230774793541115201330394642058838015 rfl
  have hInt118 : (1486767575322394658528656857802541291358067305972210552993936640120218948099735609916596375834801720385558331487941926839640589986616621424869946507154771386381191 : Int) * 1099511627776 ≤ (274176588506 : Int) * 5962282358887259289769671377442777726438429662719297146506476406079242305983505541627182662064724963201761982709809178380325470255533459076531872757837650869616640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912263352173821906557137612769901321340831379877791616795930601247378055457665609312642122505044010676413814953319605616492401024758665535416671427443008810778624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) + ((q11EdgeS004G012082P08LogUp - q11EdgeS004G012082P08LogDown) / q11EdgeS004G012082P08LogDown)) + ((q11EdgeS004G012082P08LogK : Rat) * L2.hi))) = N3.frac (274176588506) 1099511627776 := root129_rup_cert (274176588506 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G012082P08LogPositive.lo = N3.frac (274176588497) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G012082P08LogPositive.hi = N3.frac (137088294253) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274176588497 : Int) * 1099511627776 = (274176588497 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) + ((q11EdgeS004G012082P08LogK : Rat) * L2.lo))) = q11EdgeS004G012082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274176588506 : Int) * 549755813888 = (137088294253 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P08LogY * q11EdgeS004G012082P08LogP6) / ((1 : Rat) - (q11EdgeS004G012082P08LogY ^ 2))))) + ((q11EdgeS004G012082P08LogUp - q11EdgeS004G012082P08LogDown) / q11EdgeS004G012082P08LogDown)) + ((q11EdgeS004G012082P08LogK : Rat) * L2.hi))) = q11EdgeS004G012082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G012082P08LogValue : QI := ⟨((274176588497 : Rat) / 1099511627776), ((137088294253 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082P08LogValue_exact : logI q11EdgeS004G012082P08LogArgument = q11EdgeS004G012082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P08LogArgument q11EdgeS004G012082P08LogK q11EdgeS004G012082P08LogPositive q11EdgeS004G012082P08LogValue q11EdgeS004G012082P08LogK_exact q11EdgeS004G012082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P08LogArgument = N3.frac (39625514741898769418926490620140780805242641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (39625514741898769418926490620140780805242641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39625514741898769418926490620140780805242640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P08LogPositive.lo = N3.frac (274176588497) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082P08LogPositive.hi = N3.frac (137088294253) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G012082P08LogValue.lo = N3.frac (274176588497) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082P08LogValue.hi = N3.frac (137088294253) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274176588497 : Int) * 1099511627776 = (274176588497 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082P08LogPositive.lo = q11EdgeS004G012082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137088294253 : Int) * 549755813888 = (137088294253 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G012082P08LogPositive.hi = q11EdgeS004G012082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P08AtanMagnitude : Rat := ((5002110856265853502871 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082P08AtanReduced : Rat := ((3821570583350000000000 : Rat) / 5002110856265853502871)
def q11EdgeS004G012082P08AtanRatio : Rat := ((279949764602439491387 : Rat) / 31473155175113414011484)
def q11EdgeS004G012082P08AtanDown : Rat := ((1222502239 : Rat) / 137438953472)
def q11EdgeS004G012082P08AtanUp : Rat := ((9780017913 : Rat) / 1099511627776)
def q11EdgeS004G012082P08AtanIndex : Nat := 3
theorem q11EdgeS004G012082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P08AtanArgument = q11EdgeS004G012082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P08AtanArgument = N3.frac (5002110856265853502871) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (5002110856265853502871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5002110856265853502871 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P08AtanMagnitude = N3.frac (5002110856265853502871) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002110856265853502871 : Int) * 3821570583350000000000 = (5002110856265853502871 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082P08AtanArgument = q11EdgeS004G012082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P08AtanMagnitude = q11EdgeS004G012082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P08AtanMagnitude = N3.frac (5002110856265853502871) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (5002110856265853502871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180540272915853502870 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (5002110856265853502871 : Int) = (3821570583350000000000 : Int) * 1 * (5002110856265853502871 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P08AtanMagnitude) = N3.frac (3821570583350000000000) (5002110856265853502871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P08AtanReduced = N3.frac (3821570583350000000000) (5002110856265853502871) := rfl
  have hInt14 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 5002110856265853502871 = (3821570583350000000000 : Int) * 5002110856265853502871 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P08AtanMagnitude) = q11EdgeS004G012082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P08AtanIndex_exact : atIdx q11EdgeS004G012082P08AtanReduced = q11EdgeS004G012082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P08AtanReduced = N3.frac (3821570583350000000000) (5002110856265853502871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5002110856265853502871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002110856265853502870 rfl
  have hInt12 : (1 : Int) * 5002110856265853502871 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25570453810534146497129 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5002110856265853502871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002110856265853502870 rfl
  have hInt24 : (3 : Int) * 5002110856265853502871 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15566232098002439491387 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5002110856265853502871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002110856265853502870 rfl
  have hInt36 : (5 : Int) * 5002110856265853502871 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5562010385470732485645 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G012082P08AtanIndex]
theorem q11EdgeS004G012082P08AtanRatio_exact : (q11EdgeS004G012082P08AtanReduced - (q11EdgeS004G012082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P08AtanReduced * ((q11EdgeS004G012082P08AtanIndex : Rat) / 4)) = q11EdgeS004G012082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P08AtanReduced = N3.frac (3821570583350000000000) (5002110856265853502871) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G012082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G012082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20008443425063414011484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 4 - (3 : Int) * 5002110856265853502871) * (20008443425063414011484 : Int) = (279949764602439491387 : Int) * 5002110856265853502871 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082P08AtanReduced - ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (279949764602439491387) (20008443425063414011484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (3 : Int) * (5002110856265853502871 : Int) = (2866177937512500000000 : Int) * 5002110856265853502871 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082P08AtanReduced * ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2866177937512500000000) (5002110856265853502871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5002110856265853502871 + (2866177937512500000000 : Int) * 1) * (5002110856265853502871 : Int) = (7868288793778353502871 : Int) * 1 * 5002110856265853502871 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P08AtanReduced * ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7868288793778353502871) (5002110856265853502871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20008443425063414011484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5002110856265853502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31473155175113414011484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7868288793778353502871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (279949764602439491387 : Int) * 5002110856265853502871 * (31473155175113414011484 : Int) = (279949764602439491387 : Int) * 20008443425063414011484 * (7868288793778353502871 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P08AtanReduced - ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P08AtanReduced * ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (279949764602439491387) (31473155175113414011484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P08AtanRatio = N3.frac (279949764602439491387) (31473155175113414011484) := rfl
  have hInt35 : (31473155175113414011484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31473155175113414011484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (279949764602439491387 : Int) * 31473155175113414011484 = (279949764602439491387 : Int) * 31473155175113414011484 := rfl
  have hBridge38 : ((q11EdgeS004G012082P08AtanReduced - ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P08AtanReduced * ((q11EdgeS004G012082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P08AtanDown_exact : rdn q11EdgeS004G012082P08AtanRatio = q11EdgeS004G012082P08AtanDown := by
  have hBridge1 : q11EdgeS004G012082P08AtanRatio = N3.frac (279949764602439491387) (31473155175113414011484) := rfl
  have hInt2 : 0 < (31473155175113414011484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9780017912 : Int) * 31473155175113414011484 ≤ (279949764602439491387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13771585011680608263904 rfl
  have hInt4 : (279949764602439491387 : Int) * 1099511627776 < ((9780017912 : Int)+1) * 31473155175113414011484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17701570163432805747579 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P08AtanRatio) = N3.frac (9780017912) 1099511627776 := root129_rdn_cert (9780017912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9780017912 : Int) * 137438953472 = (1222502239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P08AtanRatio) = q11EdgeS004G012082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P08AtanUp_exact : rup q11EdgeS004G012082P08AtanRatio = q11EdgeS004G012082P08AtanUp := by
  have hBridge1 : q11EdgeS004G012082P08AtanRatio = N3.frac (279949764602439491387) (31473155175113414011484) := rfl
  have hInt2 : 0 < (31473155175113414011484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9780017913 : Int)-1) * 31473155175113414011484 < (279949764602439491387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13771585011680608263903 rfl
  have hInt4 : (279949764602439491387 : Int) * 1099511627776 ≤ (9780017913 : Int) * 31473155175113414011484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17701570163432805747580 rfl
  have hBridge5 : (rup q11EdgeS004G012082P08AtanRatio) = N3.frac (9780017913) 1099511627776 := root129_rup_cert (9780017913 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P08AtanUp = N3.frac (9780017913) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9780017913 : Int) * 1099511627776 = (9780017913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P08AtanRatio) = q11EdgeS004G012082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P08AtanH0 : Rat := ((1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291 : Rat) / (495 * 2 ^ 370))
def q11EdgeS004G012082P08AtanH1 : Rat := ((21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509 : Rat) / (495 * 2 ^ 296))
def q11EdgeS004G012082P08AtanH2 : Rat := ((667220973260428537872040801605783343616640225445352400599129540942611 : Rat) / (495 * 2 ^ 222))
def q11EdgeS004G012082P08AtanH3 : Rat := ((35322206784507905573213456837984569490936292799 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G012082P08AtanH4 : Rat := ((207770674640745149284535 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G012082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P08AtanP1 : Rat := ((1494511724360013121 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G012082P08AtanP2 : Rat := ((2233565294249539836386270655292160641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G012082P08AtanP3 : Rat := ((3338089519379559879624383476282547383428301003199770561 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G012082P08AtanP4 : Rat := ((4988813923676033472107895157446101604116428524021424941413937550149530881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G012082P08AtanP5 : Rat := ((7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G012082P08AtanP6 : Rat := ((11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G012082P08AtanH6_exact : hsum (-q11EdgeS004G012082P08AtanDown ^ 2) 6 0 = q11EdgeS004G012082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge8 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (-1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P08AtanH5_exact : hsum (-q11EdgeS004G012082P08AtanDown ^ 2) 5 1 = q11EdgeS004G012082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge8 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (-1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1494511724360013121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH6)) = q11EdgeS004G012082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P08AtanDown ^ 2) 5 0 q11EdgeS004G012082P08AtanH6 q11EdgeS004G012082P08AtanH5 q11EdgeS004G012082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5627c268a086e068 : q11EdgeS004G012082P08AtanH4 = N3.frac (207770674640745149284535) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanH4_exact : hsum (-q11EdgeS004G012082P08AtanDown ^ 2) 4 2 = q11EdgeS004G012082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge8 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (-1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P08AtanH4 = N3.frac (207770674640745149284535) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5627c268a086e068
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1494511724360013121 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-1494511724360013121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH5) = N3.frac (-1494511724360013121) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-1494511724360013121 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207770674640745149284535 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH5)) = N3.frac (207770674640745149284535) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207770674640745149284535 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207770674640745149284535 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH5)) = q11EdgeS004G012082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P08AtanDown ^ 2) 4 1 q11EdgeS004G012082P08AtanH5 q11EdgeS004G012082P08AtanH4 q11EdgeS004G012082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d7b8de23b702933 : q11EdgeS004G012082P08AtanH3 = N3.frac (35322206784507905573213456837984569490936292799) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanH3_exact : hsum (-q11EdgeS004G012082P08AtanDown ^ 2) 3 3 = q11EdgeS004G012082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge8 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (-1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P08AtanH3 = N3.frac (35322206784507905573213456837984569490936292799) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d7b8de23b702933
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P08AtanH4 = N3.frac (207770674640745149284535) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5627c268a086e068
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1494511724360013121 : Int) * (207770674640745149284535 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-310515709228783282731557984347876362383735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH4) = N3.frac (-310515709228783282731557984347876362383735) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-310515709228783282731557984347876362383735 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35322206784507905573213456837984569490936292799 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH4)) = N3.frac (35322206784507905573213456837984569490936292799) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35322206784507905573213456837984569490936292799 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35322206784507905573213456837984569490936292799 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH4)) = q11EdgeS004G012082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P08AtanDown ^ 2) 3 2 q11EdgeS004G012082P08AtanH4 q11EdgeS004G012082P08AtanH3 q11EdgeS004G012082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a3ea0833a345f8a : q11EdgeS004G012082P08AtanH2 = N3.frac (667220973260428537872040801605783343616640225445352400599129540942611) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanH2_exact : hsum (-q11EdgeS004G012082P08AtanDown ^ 2) 2 4 = q11EdgeS004G012082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge8 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (-1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P08AtanH2 = N3.frac (667220973260428537872040801605783343616640225445352400599129540942611) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0a3ea0833a345f8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P08AtanH3 = N3.frac (35322206784507905573213456837984569490936292799) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d7b8de23b702933
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1494511724360013121 : Int) * (35322206784507905573213456837984569490936292799 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-7541350309959409193564359590503111175819802505353661636962545097 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH3) = N3.frac (-7541350309959409193564359590503111175819802505353661636962545097) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-7541350309959409193564359590503111175819802505353661636962545097 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (667220973260428537872040801605783343616640225445352400599129540942611 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH3)) = N3.frac (667220973260428537872040801605783343616640225445352400599129540942611) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (667220973260428537872040801605783343616640225445352400599129540942611 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (667220973260428537872040801605783343616640225445352400599129540942611 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH3)) = q11EdgeS004G012082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P08AtanDown ^ 2) 2 3 q11EdgeS004G012082P08AtanH3 q11EdgeS004G012082P08AtanH2 q11EdgeS004G012082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11a4df93c6f4f6f4 : q11EdgeS004G012082P08AtanH1 = N3.frac (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanH1_exact : hsum (-q11EdgeS004G012082P08AtanDown ^ 2) 1 5 = q11EdgeS004G012082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge8 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (-1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P08AtanH1 = N3.frac (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_11a4df93c6f4f6f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P08AtanH2 = N3.frac (667220973260428537872040801605783343616640225445352400599129540942611) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0a3ea0833a345f8a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1494511724360013121 : Int) * (667220973260428537872040801605783343616640225445352400599129540942611 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-997169567276609260094087413522981340864429251603324359103668655818005046589410667998931 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH2) = N3.frac (-997169567276609260094087413522981340864429251603324359103668655818005046589410667998931) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-997169567276609260094087413522981340864429251603324359103668655818005046589410667998931 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH2)) = N3.frac (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH2)) = q11EdgeS004G012082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P08AtanDown ^ 2) 1 4 q11EdgeS004G012082P08AtanH2 q11EdgeS004G012082P08AtanH1 q11EdgeS004G012082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85a6c19de74ea979 : q11EdgeS004G012082P08AtanH0 = N3.frac (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanH0_exact : hsum (-q11EdgeS004G012082P08AtanDown ^ 2) 0 6 = q11EdgeS004G012082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge8 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (-1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P08AtanH0 = N3.frac (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85a6c19de74ea979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P08AtanH1 = N3.frac (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_11a4df93c6f4f6f4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1494511724360013121 : Int) * (21005936336382111155383252074308189304502403380428364260326094715311239148762820371848286509 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-31393618135883085565579685623919348635191662985600152122188902349451943052994620833356789987843013680607284589 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH1) = N3.frac (-31393618135883085565579685623919348635191662985600152122188902349451943052994620833356789987843013680607284589) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-31393618135883085565579685623919348635191662985600152122188902349451943052994620833356789987843013680607284589 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH1)) = N3.frac (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P08AtanDown ^ 2)) * q11EdgeS004G012082P08AtanH1)) = q11EdgeS004G012082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P08AtanDown ^ 2) 0 5 q11EdgeS004G012082P08AtanH1 q11EdgeS004G012082P08AtanH0 q11EdgeS004G012082P08AtanH1_exact hBridge33
theorem q11EdgeS004G012082P08AtanP0_exact : (q11EdgeS004G012082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_99e1a6d8b5e76022 : q11EdgeS004G012082P08AtanP1 = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanP1_exact : (q11EdgeS004G012082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P08AtanP1 = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_99e1a6d8b5e76022
  have hBridge2 : q11EdgeS004G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge10 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1494511724360013121 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08AtanP0 * (q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1494511724360013121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (1494511724360013121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P08AtanP0 * (q11EdgeS004G012082P08AtanDown ^ 2)) = q11EdgeS004G012082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08AtanDown ^ 2) 0 q11EdgeS004G012082P08AtanP0 q11EdgeS004G012082P08AtanP1 q11EdgeS004G012082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5663415962c539ac : q11EdgeS004G012082P08AtanP2 = N3.frac (2233565294249539836386270655292160641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanP2_exact : (q11EdgeS004G012082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P08AtanP2 = N3.frac (2233565294249539836386270655292160641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5663415962c539ac
  have hBridge2 : q11EdgeS004G012082P08AtanP1 = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_99e1a6d8b5e76022
  have hBridge3 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge10 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1494511724360013121 : Int) * (1494511724360013121 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2233565294249539836386270655292160641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08AtanP1 * (q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (2233565294249539836386270655292160641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2233565294249539836386270655292160641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2233565294249539836386270655292160641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P08AtanP1 * (q11EdgeS004G012082P08AtanDown ^ 2)) = q11EdgeS004G012082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08AtanDown ^ 2) 1 q11EdgeS004G012082P08AtanP1 q11EdgeS004G012082P08AtanP2 q11EdgeS004G012082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac9f29dc822b087d : q11EdgeS004G012082P08AtanP3 = N3.frac (3338089519379559879624383476282547383428301003199770561) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanP3_exact : (q11EdgeS004G012082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P08AtanP3 = N3.frac (3338089519379559879624383476282547383428301003199770561) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ac9f29dc822b087d
  have hBridge2 : q11EdgeS004G012082P08AtanP2 = N3.frac (2233565294249539836386270655292160641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5663415962c539ac
  have hBridge3 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge10 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2233565294249539836386270655292160641 : Int) * (1494511724360013121 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3338089519379559879624383476282547383428301003199770561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08AtanP2 * (q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (3338089519379559879624383476282547383428301003199770561) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3338089519379559879624383476282547383428301003199770561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3338089519379559879624383476282547383428301003199770561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P08AtanP2 * (q11EdgeS004G012082P08AtanDown ^ 2)) = q11EdgeS004G012082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08AtanDown ^ 2) 2 q11EdgeS004G012082P08AtanP2 q11EdgeS004G012082P08AtanP3 q11EdgeS004G012082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2421048b3fd3f466 : q11EdgeS004G012082P08AtanP4 = N3.frac (4988813923676033472107895157446101604116428524021424941413937550149530881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanP4_exact : (q11EdgeS004G012082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P08AtanP4 = N3.frac (4988813923676033472107895157446101604116428524021424941413937550149530881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2421048b3fd3f466
  have hBridge2 : q11EdgeS004G012082P08AtanP3 = N3.frac (3338089519379559879624383476282547383428301003199770561) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ac9f29dc822b087d
  have hBridge3 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge10 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3338089519379559879624383476282547383428301003199770561 : Int) * (1494511724360013121 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (4988813923676033472107895157446101604116428524021424941413937550149530881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08AtanP3 * (q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (4988813923676033472107895157446101604116428524021424941413937550149530881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4988813923676033472107895157446101604116428524021424941413937550149530881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (4988813923676033472107895157446101604116428524021424941413937550149530881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P08AtanP3 * (q11EdgeS004G012082P08AtanDown ^ 2)) = q11EdgeS004G012082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08AtanDown ^ 2) 3 q11EdgeS004G012082P08AtanP3 q11EdgeS004G012082P08AtanP4 q11EdgeS004G012082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9695c459f654136c : q11EdgeS004G012082P08AtanP5 = N3.frac (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanP5_exact : (q11EdgeS004G012082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P08AtanP5 = N3.frac (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9695c459f654136c
  have hBridge2 : q11EdgeS004G012082P08AtanP4 = N3.frac (4988813923676033472107895157446101604116428524021424941413937550149530881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2421048b3fd3f466
  have hBridge3 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge10 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4988813923676033472107895157446101604116428524021424941413937550149530881 : Int) * (1494511724360013121 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08AtanP4 * (q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P08AtanP4 * (q11EdgeS004G012082P08AtanDown ^ 2)) = q11EdgeS004G012082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08AtanDown ^ 2) 4 q11EdgeS004G012082P08AtanP4 q11EdgeS004G012082P08AtanP5 q11EdgeS004G012082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_53e697a118c31c9a : q11EdgeS004G012082P08AtanP6 = N3.frac (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanP6_exact : (q11EdgeS004G012082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P08AtanP6 = N3.frac (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_53e697a118c31c9a
  have hBridge2 : q11EdgeS004G012082P08AtanP5 = N3.frac (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9695c459f654136c
  have hBridge3 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1222502239 : Int) * (1222502239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1494511724360013121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P08AtanDown ^ 2) = (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanDown) := pow_two q11EdgeS004G012082P08AtanDown
  have hBridge10 : (q11EdgeS004G012082P08AtanDown ^ 2) = N3.frac (1494511724360013121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7455840899584311672632540908960054529820166517939097082435519469727985665082975473154689601 : Int) * (1494511724360013121 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P08AtanP5 * (q11EdgeS004G012082P08AtanDown ^ 2)) = N3.frac (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P08AtanP5 * (q11EdgeS004G012082P08AtanDown ^ 2)) = q11EdgeS004G012082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P08AtanDown ^ 2) 5 q11EdgeS004G012082P08AtanP5 q11EdgeS004G012082P08AtanP6 q11EdgeS004G012082P08AtanP5_exact hBridge19
def q11EdgeS004G012082P08AtanSeries : QI := ⟨((357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503 : Rat) / (6435 * 2 ^ 481)), ((357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS004G012082P08AtanShifted : QI := ⟨((2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199 : Rat) / (613689422607421875 * 2 ^ 481)), ((2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS004G012082P08AtanPositive : QI := ⟨((3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199 : Rat) / (613689422607421875 * 2 ^ 481)), ((3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS004G012082P08AtanValue : QI := ⟨((63112007161 : Rat) / 68719476736), ((504896057289 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_46e9bf06877f6ad9 : q11EdgeS004G012082P08AtanSeries.lo = N3.frac (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13d0beda61817686 : q11EdgeS004G012082P08AtanSeries.hi = N3.frac (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanSeries_exact : atser q11EdgeS004G012082P08AtanRatio = q11EdgeS004G012082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P08AtanRatio q11EdgeS004G012082P08AtanDown q11EdgeS004G012082P08AtanUp q11EdgeS004G012082P08AtanH0 q11EdgeS004G012082P08AtanP6 q11EdgeS004G012082P08AtanSeries
    q11EdgeS004G012082P08AtanDown_exact q11EdgeS004G012082P08AtanUp_exact q11EdgeS004G012082P08AtanH0_exact q11EdgeS004G012082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P08AtanDown = N3.frac (1222502239) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G012082P08AtanUp = N3.frac (9780017913) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P08AtanH0 = N3.frac (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_85a6c19de74ea979
  have hBridge7 : q11EdgeS004G012082P08AtanP6 = N3.frac (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_53e697a118c31c9a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1222502239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1222502239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (1222502239 : Int) * (1190397870738264703467054345214955233087550778727663575911989458747896658707039733202046391511283717179146593350291 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (1455264062278361182963144999759961708734297710020762292791153580263701801809974918901464353004414938015749474479953258801549 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanH0) = N3.frac (1455264062278361182963144999759961708734297710020762292791153580263701801809974918901464353004414938015749474479953258801549) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1222502239 : Int) * (11142841639391661073158177980251589481290432568302982624537035150108343312923481417763913598332253643042254721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (13622148852978736259865015382018065924186402424028916688874621809429150792629633668891278747363726744535063168030820319 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanP6) = N3.frac (13622148852978736259865015382018065924186402424028916688874621809429150792629633668891278747363726744535063168030820319) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13622148852978736259865015382018065924186402424028916688874621809429150792629633668891278747363726744535063168030820319 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (13622148852978736259865015382018065924186402424028916688874621809429150792629633668891278747363726744535063168030820319 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanP6) / (13 : Rat)) = N3.frac (13622148852978736259865015382018065924186402424028916688874621809429150792629633668891278747363726744535063168030820319) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((1455264062278361182963144999759961708734297710020762292791153580263701801809974918901464353004414938015749474479953258801549 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (13622148852978736259865015382018065924186402424028916688874621809429150792629633668891278747363726744535063168030820319 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanH0) - ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanP6) / (13 : Rat))) = N3.frac (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((1455264062278361182963144999759961708734297710020762292791153580263701801809974918901464353004414938015749474479953258801549 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (13622148852978736259865015382018065924186402424028916688874621809429150792629633668891278747363726744535063168030820319 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (357359092034258955198438399034847516174891004395620402997601596701933956751608937443833764429902767935028419270544128149463645694813767169218443313 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanH0) + ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanP6) / (13 : Rat))) = N3.frac (357359092034258955198438399034847516174891004395620402997601596701933956751608937443833764429902767935028419270544128149463645694813767169218443313) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9780017913 : Int) * 137438953472 - (1222502239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G012082P08AtanUp - q11EdgeS004G012082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((357359092034258955198438399034847516174891004395620402997601596701933956751608937443833764429902767935028419270544128149463645694813767169218443313 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanH0) + ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P08AtanUp - q11EdgeS004G012082P08AtanDown)) = N3.frac (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082P08AtanSeries.lo = N3.frac (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46e9bf06877f6ad9
  have hBridge52 : q11EdgeS004G012082P08AtanSeries.hi = N3.frac (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_13d0beda61817686
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanH0) - ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanP6) / (13 : Rat))) = q11EdgeS004G012082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanH0) + ((q11EdgeS004G012082P08AtanDown * q11EdgeS004G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P08AtanUp - q11EdgeS004G012082P08AtanDown)) = q11EdgeS004G012082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ebcb67fc62d31111 : q11EdgeS004G012082P08AtanShifted.lo = N3.frac (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4feab24081479020 : q11EdgeS004G012082P08AtanShifted.hi = N3.frac (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanShifted_exact : atanS q11EdgeS004G012082P08AtanReduced = q11EdgeS004G012082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P08AtanReduced q11EdgeS004G012082P08AtanRatio q11EdgeS004G012082P08AtanIndex q11EdgeS004G012082P08AtanSeries q11EdgeS004G012082P08AtanShifted
    q11EdgeS004G012082P08AtanIndex_exact q11EdgeS004G012082P08AtanRatio_exact q11EdgeS004G012082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P08AtanSeries.lo = N3.frac (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46e9bf06877f6ad9
  have hBridge9 : q11EdgeS004G012082P08AtanSeries.hi = N3.frac (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_13d0beda61817686
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (357359092034258955198438385548920151725942107129255174799716331757395556962981415457958173095043483231691087068178168259374168605101230818706327503 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G012082P08AtanSeries.lo) = N3.frac (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (357359092070799636376893323571448287298010607353164794841530438248116686686979357904847167840871825836146142273540275231778667999519198118282000433 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G012082P08AtanSeries.hi) = N3.frac (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P08AtanShifted.lo = N3.frac (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ebcb67fc62d31111
  have hBridge21 : q11EdgeS004G012082P08AtanShifted.hi = N3.frac (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4feab24081479020
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G012082P08AtanSeries.lo) = q11EdgeS004G012082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G012082P08AtanSeries.hi) = q11EdgeS004G012082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c99ff5c4e0fb4b7e : q11EdgeS004G012082P08AtanPositive.lo = N3.frac (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e76dd38072982db5 : q11EdgeS004G012082P08AtanPositive.hi = N3.frac (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P08AtanPositive_exact : atanP q11EdgeS004G012082P08AtanMagnitude = q11EdgeS004G012082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P08AtanMagnitude q11EdgeS004G012082P08AtanReduced q11EdgeS004G012082P08AtanShifted q11EdgeS004G012082P08AtanPositive
    q11EdgeS004G012082P08AtanReduced_exact q11EdgeS004G012082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P08AtanMagnitude = N3.frac (5002110856265853502871) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (5002110856265853502871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180540272915853502870 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P08AtanShifted.lo = N3.frac (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ebcb67fc62d31111
  have hBridge24 : q11EdgeS004G012082P08AtanShifted.hi = N3.frac (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4feab24081479020
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (2499698759331103936225291396418341184663416644177970465456885353103967908300074226348534585478206485858703832741142834104450082215157828323590354853288121671710561 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P08AtanShifted.hi) = N3.frac (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (2499698759327619145307071654419182806482917600086617271182288322026886293954947569576181648826553317548976793904493011045250608643575942934620925038282586523863199 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P08AtanShifted.lo) = N3.frac (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P08AtanPositive.lo = N3.frac (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c99ff5c4e0fb4b7e
  have hBridge46 : q11EdgeS004G012082P08AtanPositive.hi = N3.frac (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e76dd38072982db5
  have hInt47 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P08AtanShifted.hi) = q11EdgeS004G012082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P08AtanShifted.lo) = q11EdgeS004G012082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P08AtanValue_exact : atanI q11EdgeS004G012082P08AtanArgument = q11EdgeS004G012082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P08AtanArgument q11EdgeS004G012082P08AtanMagnitude q11EdgeS004G012082P08AtanPositive q11EdgeS004G012082P08AtanValue
    q11EdgeS004G012082P08AtanMagnitude_exact q11EdgeS004G012082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P08AtanArgument = N3.frac (5002110856265853502871) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (5002110856265853502871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5002110856265853502871 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P08AtanPositive.lo = N3.frac (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c99ff5c4e0fb4b7e
  have hBridge10 : q11EdgeS004G012082P08AtanPositive.hi = N3.frac (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e76dd38072982db5
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1009792114576 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1318066171184414755458726332893113631657732575031832957969261763202654653879018339965230126044061248673967509729145035926226415535405517689187715807670136601575424 rfl
  have hInt13 : (3518914386296464149366610010134249027082240710509874876720290544572856468121639631330319386618500452056331780642563402555495430300572961517961451744247551428823199 : Int) * 1099511627776 < ((1009792114576 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2513501959553540339630342685226512447423274247182119937343748459268442746653740709540798959728180502885001282569410646891653780749121329376924284192329863398424575 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P08AtanPositive.lo) = N3.frac (1009792114576) 1099511627776 := root129_rdn_cert (1009792114576 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1009792114578 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1318066196461538443734711063577068360558071780731316794962237777268619847703511921756267970561337546757408287019338363641486535496040407495170720965473026646736895 rfl
  have hInt17 : (3518914386299948940303987592787097180738185099691826201390292609761007846943331339215027810272817415613588964908074434372489747833647625321020282540675720812001121 : Int) * 1099511627776 ≤ (1009792114578 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2513501934276416651354357954542557718522935041482636100350772445202477552829247127749761115210904204801560505279217319176393660788486439570941279034526973353263104 rfl
  have hBridge18 : (rup q11EdgeS004G012082P08AtanPositive.hi) = N3.frac (1009792114578) 1099511627776 := root129_rup_cert (1009792114578 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P08AtanValue.lo = N3.frac (63112007161) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G012082P08AtanValue.hi = N3.frac (504896057289) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1009792114576 : Int) * 68719476736 = (63112007161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P08AtanPositive.lo) = q11EdgeS004G012082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1009792114578 : Int) * 549755813888 = (504896057289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P08AtanPositive.hi) = q11EdgeS004G012082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P08 : EV := ⟨⟨((-171883947581 : Rat) / 1099511627776), ((-171883947575 : Rat) / 1099511627776)⟩, ⟨((274176588497 : Rat) / 2199023255552), ((137088294253 : Rat) / 1099511627776)⟩, ⟨((63112007161 : Rat) / 68719476736), ((504896057289 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G012082P08AtU_exact : edge q11EdgeS004G012082P08U q11EdgeS004G012082Y = q11EdgeS004G012082P08 := by
  refine q11Edge082_exact q11EdgeS004G012082P08U q11EdgeS004G012082Y q11EdgeS004G012082P08LogArgument q11EdgeS004G012082P08AtanArgument q11EdgeS004G012082P08LogValue q11EdgeS004G012082P08AtanValue q11EdgeS004G012082P08
    q11EdgeS004G012082P08LogArgument_exact q11EdgeS004G012082P08AtanArgument_exact q11EdgeS004G012082P08LogValue_exact q11EdgeS004G012082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P08U = N3.frac (5002110856265853502871) (5556984104937970645000) := rfl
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
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (5002110856265853502871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5002110856265853502871 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P08LogValue.lo = N3.frac (274176588497) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082P08LogValue.hi = N3.frac (137088294253) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (274176588497 : Int) * (2199023255552 : Int) = (274176588497 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.lo) = N3.frac (274176588497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (137088294253 : Int) * (1099511627776 : Int) = (137088294253 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.hi) = N3.frac (137088294253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P08AtanValue.lo = N3.frac (63112007161) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G012082P08AtanValue.hi = N3.frac (504896057289) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((274176588497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1924846667055 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1924846667055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5002110856265853502871 : Int) * (-1924846667055 : Int) * (2443987455498282601357621854208000 : Int) = (-1925659281984592055601228244722981 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1925659281984592055601228244722981) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (596676624877510400722075648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (63112007161 : Int) * (596676624877510400722075648 : Int) = (376854671910393980264609375 : Int) * 1111396820987594129 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.lo) = N3.frac (376854671910393980264609375) (596676624877510400722075648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (596676624877510400722075648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1925659281984592055601228244722981 : Int) * 596676624877510400722075648 + (376854671910393980264609375 : Int) * 2443987455498282601357621854208000) * (2443987455498282601357621854208000 : Int) = (-382062545839618312437388244722981 : Int) * 2443987455498282601357621854208000 * 596676624877510400722075648 := rfl
  have hBridge57 : ((q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.lo)) = N3.frac (-382062545839618312437388244722981) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((137088294253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-962423333523 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.hi) - (1 : Rat)) = N3.frac (-962423333523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5002110856265853502871 : Int) * (-962423333523 : Int) * (6109968638745706503394054635520000 : Int) = (-4814148204938970640149874271044533 : Int) * 5556984104937970645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.hi) - (1 : Rat))) = N3.frac (-4814148204938970640149874271044533) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (504896057289 : Int) * (4773412999020083205776605184 : Int) = (3014837375289123046153359375 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.hi) = N3.frac (3014837375289123046153359375) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4814148204938970640149874271044533 : Int) * 4773412999020083205776605184 + (3014837375289123046153359375 : Int) * 6109968638745706503394054635520000) * (6109968638745706503394054635520000 : Int) = (-955156364568893141073574271044533 : Int) * 6109968638745706503394054635520000 * 4773412999020083205776605184 := rfl
  have hBridge77 : ((q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.hi)) = N3.frac (-955156364568893141073574271044533) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2443987455498282601357621854208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-171883947581 : Int) * 2443987455498282601357621854208000 ≤ (-382062545839618312437388244722981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1127029548706899186055614765727744 rfl
  have hInt80 : (-382062545839618312437388244722981 : Int) * 1099511627776 < ((-171883947581 : Int)+1) * 2443987455498282601357621854208000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316957906791383415302007088480255 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.lo))) = N3.frac (-171883947581) 1099511627776 := root129_rdn_cert (-171883947581 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6109968638745706503394054635520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-171883947575 : Int)-1) * 6109968638745706503394054635520000 < (-955156364568893141073574271044533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5420908988058702107192364883771391 rfl
  have hInt84 : (-955156364568893141073574271044533 : Int) * 1099511627776 ≤ (-171883947575 : Int) * 6109968638745706503394054635520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689059650687004396201689751748608 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.hi))) = N3.frac (-171883947575) 1099511627776 := root129_rup_cert (-171883947575 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P08.g.lo = N3.frac (-171883947581) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-171883947581 : Int) * 1099511627776 = (-171883947581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.lo))) = q11EdgeS004G012082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P08.g.hi = N3.frac (-171883947575) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-171883947575 : Int) * 1099511627776 = (-171883947575 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P08AtanValue.hi))) = q11EdgeS004G012082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P08.l.lo = N3.frac (274176588497) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (274176588497 : Int) * 2199023255552 = (274176588497 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.lo) = q11EdgeS004G012082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P08.l.hi = N3.frac (137088294253) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (137088294253 : Int) * 1099511627776 = (137088294253 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P08LogValue.hi) = q11EdgeS004G012082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P08.a.lo = N3.frac (63112007161) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (63112007161 : Int) * 68719476736 = (63112007161 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G012082P08AtanValue.lo = q11EdgeS004G012082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P08.a.hi = N3.frac (504896057289) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (504896057289 : Int) * 549755813888 = (504896057289 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G012082P08AtanValue.hi = q11EdgeS004G012082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P08_exact : edge (q11EdgeS004G012082X - pinnedEdge 8) q11EdgeS004G012082Y = q11EdgeS004G012082P08 := by
  rw [q11EdgeS004G012082P08U_exact]
  exact q11EdgeS004G012082P08AtU_exact

end Li2Lean.P0.Q11Data
end
