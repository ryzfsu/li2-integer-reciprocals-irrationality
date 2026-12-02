/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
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
def q11EdgeS001G019082P02U : Rat := ((595326245768067472469 : Rat) / 313151729055571405000)
def q11EdgeS001G019082P02LogArgument : Rat := ((355481380256652100723305190074918072955961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082P02AtanArgument : Rat := ((595326245768067472469 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082P02U_exact : q11EdgeS001G019082X - pinnedEdge 2 = q11EdgeS001G019082P02U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (16 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (595326245768067472469 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 2) = N3.frac (595326245768067472469) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P02U = N3.frac (595326245768067472469) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595326245768067472469 : Int) * 313151729055571405000 = (595326245768067472469 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 2) = q11EdgeS001G019082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P02LogArgument_exact : q11EdgeS001G019082P02U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P02LogArgument := by
  have hBridge1 : q11EdgeS001G019082P02U = N3.frac (595326245768067472469) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595326245768067472469 : Int) * (595326245768067472469 : Int) * (98064005410494004120506671053674025000000 : Int) = (354413338900301474173148940074918072955961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082P02U * q11EdgeS001G019082P02U) = N3.frac (354413338900301474173148940074918072955961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02U ^ 2) = (q11EdgeS001G019082P02U * q11EdgeS001G019082P02U) := pow_two q11EdgeS001G019082P02U
  have hBridge8 : (q11EdgeS001G019082P02U ^ 2) = N3.frac (354413338900301474173148940074918072955961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((354413338900301474173148940074918072955961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (355481380256652100723305190074918072955961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P02U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (355481380256652100723305190074918072955961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P02LogArgument = N3.frac (355481380256652100723305190074918072955961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355481380256652100723305190074918072955961 : Int) * 98064005410494004120506671053674025000000 = (355481380256652100723305190074918072955961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082P02U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P02AtanArgument_exact : q11EdgeS001G019082P02U / q11EdgeS001G019082Y = q11EdgeS001G019082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P02U = N3.frac (595326245768067472469) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595326245768067472469 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (595326245768067472469 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P02U / q11EdgeS001G019082Y) = N3.frac (595326245768067472469) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P02AtanArgument = N3.frac (595326245768067472469) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595326245768067472469 : Int) * 32680902012500000000 = (595326245768067472469 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P02U / q11EdgeS001G019082Y) = q11EdgeS001G019082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P02LogK : Int := 2
def q11EdgeS001G019082P02LogDown : Rat := ((498215310263 : Rat) / 549755813888)
def q11EdgeS001G019082P02LogUp : Rat := ((996430620527 : Rat) / 1099511627776)
def q11EdgeS001G019082P02LogY : Rat := ((-51540503625 : Rat) / 1047971124151)
theorem q11EdgeS001G019082P02LogK_exact : logRed q11EdgeS001G019082P02LogArgument = q11EdgeS001G019082P02LogK := by
  have hBridge1 : q11EdgeS001G019082P02LogArgument = N3.frac (355481380256652100723305190074918072955961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-26384806533556189803859727043236962210359 : Int) * 355481380256652100723305190074918072955961 + (95644751660833040631639853287424882148857 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P02LogArgument.num = (355481380256652100723305190074918072955961 : Int) ∧ q11EdgeS001G019082P02LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-26384806533556189803859727043236962210359) (95644751660833040631639853287424882148857) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355481380256652100723305190074918072955961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355481380256652100723305190074918072955961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355481380256652100723305190074918072955961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355481380256652100723305190074918072955961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (355481380256652100723305190074918072955961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P02LogArgument / pow2z (2 : Int)) = N3.frac (355481380256652100723305190074918072955961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (392256021641976016482026684214696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392256021641976016482026684214696099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (355481380256652100723305190074918072955961 : Int) * 3 ≤ (4 : Int) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502579945797947763758191166634030181132117 rfl
  have hBridge42 : (q11EdgeS001G019082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392256021641976016482026684214696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392256021641976016482026684214696099999999 rfl
  have hInt45 : (2 : Int) * 392256021641976016482026684214696100000000 ≤ (355481380256652100723305190074918072955961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281932097486004269205862201795362018867883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355481380256652100723305190074918072955961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G019082P02LogDown_exact : rdn (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK) = q11EdgeS001G019082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogArgument = N3.frac (355481380256652100723305190074918072955961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355481380256652100723305190074918072955961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (355481380256652100723305190074918072955961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK) = N3.frac (355481380256652100723305190074918072955961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392256021641976016482026684214696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996430620526 : Int) * 392256021641976016482026684214696100000000 ≤ (355481380256652100723305190074918072955961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276532406415744039962365854137654472372736 rfl
  have hInt18 : (355481380256652100723305190074918072955961 : Int) * 1099511627776 < ((996430620526 : Int)+1) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115723615226231976519660830077041627627263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK)) = N3.frac (996430620526) 1099511627776 := root129_rdn_cert (996430620526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P02LogDown = N3.frac (498215310263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996430620526 : Int) * 549755813888 = (498215310263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK)) = q11EdgeS001G019082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P02LogUp_exact : rup (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK) = q11EdgeS001G019082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogArgument = N3.frac (355481380256652100723305190074918072955961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355481380256652100723305190074918072955961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (355481380256652100723305190074918072955961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK) = N3.frac (355481380256652100723305190074918072955961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392256021641976016482026684214696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996430620527 : Int)-1) * 392256021641976016482026684214696100000000 < (355481380256652100723305190074918072955961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276532406415744039962365854137654472372735 rfl
  have hInt18 : (355481380256652100723305190074918072955961 : Int) * 1099511627776 ≤ (996430620527 : Int) * 392256021641976016482026684214696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115723615226231976519660830077041627627264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK)) = N3.frac (996430620527) 1099511627776 := root129_rup_cert (996430620527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P02LogUp = N3.frac (996430620527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996430620527 : Int) * 1099511627776 = (996430620527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P02LogArgument / pow2z q11EdgeS001G019082P02LogK)) = q11EdgeS001G019082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P02LogY_exact : logCoordinate q11EdgeS001G019082P02LogDown = q11EdgeS001G019082P02LogY := by
  have hBridge1 : q11EdgeS001G019082P02LogDown = N3.frac (498215310263) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498215310263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51540503625 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P02LogDown - (1 : Rat)) = N3.frac (-51540503625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498215310263 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047971124151 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P02LogDown + (1 : Rat)) = N3.frac (1047971124151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51540503625 : Int) * 549755813888 * (1047971124151 : Int) = (-51540503625 : Int) * 549755813888 * (1047971124151 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P02LogDown - (1 : Rat)) / (q11EdgeS001G019082P02LogDown + (1 : Rat))) = N3.frac (-51540503625) (1047971124151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P02LogDown = ((q11EdgeS001G019082P02LogDown - (1 : Rat)) / (q11EdgeS001G019082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P02LogDown = N3.frac (-51540503625) (1047971124151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt23 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51540503625 : Int) * 1047971124151 = (-51540503625 : Int) * 1047971124151 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P02LogDown = q11EdgeS001G019082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P02LogH0 : Rat := ((17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636 : Rat) / 17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011)
def q11EdgeS001G019082P02LogH1 : Rat := ((16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211 : Rat) / 48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633)
def q11EdgeS001G019082P02LogH2 : Rat := ((14596195838016294286433703405926042554398117202547272169893439903699109536 : Rat) / 72854869890992930205004726005845189154424750271663485977758267710998282055)
def q11EdgeS001G019082P02LogH3 : Rat := ((1898933636564756691147208405333801822510149797873 : Rat) / 13267526083815763927285280489006042512500599397611)
def q11EdgeS001G019082P02LogH4 : Rat := ((12104586059222684953444436 : Rat) / 108726104228376754891609299)
def q11EdgeS001G019082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P02LogP1 : Rat := ((2656423513918638140625 : Rat) / 1098243477054310655470801)
def q11EdgeS001G019082P02LogP2 : Rat := ((7056585885299845083233597064660957275390625 : Rat) / 1206138734892342175207752771727822046590963581601)
def q11EdgeS001G019082P02LogP3 : Rat := ((18745280673696878471191638521995408249446672197263034820556640625 : Rat) / 1324633998018053276454631381924457984625904550393881563231968503836332401)
def q11EdgeS001G019082P02LogP4 : Rat := ((49795404356612998389155609482467249591757294263472377075451993426141798496246337890625 : Rat) / 1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201)
def q11EdgeS001G019082P02LogP5 : Rat := ((132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625 : Rat) / 1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001)
def q11EdgeS001G019082P02LogP6 : Rat := ((351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625 : Rat) / 1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801)
theorem q11EdgeS001G019082P02LogH6_exact : hsum (q11EdgeS001G019082P02LogY ^ 2) 6 0 = q11EdgeS001G019082P02LogH6 := by
  have hBridge1 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt2 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge6 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge8 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P02LogH5_exact : hsum (q11EdgeS001G019082P02LogY ^ 2) 5 1 = q11EdgeS001G019082P02LogH5 := by
  have hBridge1 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt2 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge6 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge8 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656423513918638140625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1098243477054310655470801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH6)) = q11EdgeS001G019082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 5 0 q11EdgeS001G019082P02LogH6 q11EdgeS001G019082P02LogH5 q11EdgeS001G019082P02LogH6_exact hBridge32
theorem q11EdgeS001G019082P02LogH4_exact : hsum (q11EdgeS001G019082P02LogY ^ 2) 4 2 = q11EdgeS001G019082P02LogH4 := by
  have hBridge1 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt2 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge6 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge8 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogH4 = N3.frac (12104586059222684953444436) (108726104228376754891609299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12080678247597417210178811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656423513918638140625 : Int) * (1 : Int) * (12080678247597417210178811 : Int) = (2656423513918638140625 : Int) * 1098243477054310655470801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH5) = N3.frac (2656423513918638140625) (12080678247597417210178811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12080678247597417210178811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108726104228376754891609299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12080678247597417210178811 + (2656423513918638140625 : Int) * 9) * (108726104228376754891609299 : Int) = (12104586059222684953444436 : Int) * 9 * 12080678247597417210178811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH5)) = N3.frac (12104586059222684953444436) (108726104228376754891609299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108726104228376754891609299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108726104228376754891609299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12104586059222684953444436 : Int) * 108726104228376754891609299 = (12104586059222684953444436 : Int) * 108726104228376754891609299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH5)) = q11EdgeS001G019082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 4 1 q11EdgeS001G019082P02LogH5 q11EdgeS001G019082P02LogH4 q11EdgeS001G019082P02LogH5_exact hBridge32
theorem q11EdgeS001G019082P02LogH3_exact : hsum (q11EdgeS001G019082P02LogY ^ 2) 3 3 = q11EdgeS001G019082P02LogH3 := by
  have hBridge1 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt2 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge6 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge8 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogH3 = N3.frac (1898933636564756691147208405333801822510149797873) (13267526083815763927285280489006042512500599397611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P02LogH4 = N3.frac (12104586059222684953444436) (108726104228376754891609299) := rfl
  have hInt19 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108726104228376754891609299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13267526083815763927285280489006042512500599397611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656423513918638140625 : Int) * (12104586059222684953444436 : Int) * (13267526083815763927285280489006042512500599397611 : Int) = (3572767448218987249311192618652892152921312500 : Int) * 1098243477054310655470801 * 108726104228376754891609299 := rfl
  have hBridge23 : ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH4) = N3.frac (3572767448218987249311192618652892152921312500) (13267526083815763927285280489006042512500599397611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13267526083815763927285280489006042512500599397611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13267526083815763927285280489006042512500599397611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13267526083815763927285280489006042512500599397611 + (3572767448218987249311192618652892152921312500 : Int) * 7) * (13267526083815763927285280489006042512500599397611 : Int) = (1898933636564756691147208405333801822510149797873 : Int) * 7 * 13267526083815763927285280489006042512500599397611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH4)) = N3.frac (1898933636564756691147208405333801822510149797873) (13267526083815763927285280489006042512500599397611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13267526083815763927285280489006042512500599397611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13267526083815763927285280489006042512500599397611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1898933636564756691147208405333801822510149797873 : Int) * 13267526083815763927285280489006042512500599397611 = (1898933636564756691147208405333801822510149797873 : Int) * 13267526083815763927285280489006042512500599397611 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH4)) = q11EdgeS001G019082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 3 2 q11EdgeS001G019082P02LogH4 q11EdgeS001G019082P02LogH3 q11EdgeS001G019082P02LogH4_exact hBridge32
theorem q11EdgeS001G019082P02LogH2_exact : hsum (q11EdgeS001G019082P02LogY ^ 2) 2 4 = q11EdgeS001G019082P02LogH2 := by
  have hBridge1 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt2 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge6 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge8 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogH2 = N3.frac (14596195838016294286433703405926042554398117202547272169893439903699109536) (72854869890992930205004726005845189154424750271663485977758267710998282055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P02LogH3 = N3.frac (1898933636564756691147208405333801822510149797873) (13267526083815763927285280489006042512500599397611) := rfl
  have hInt19 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13267526083815763927285280489006042512500599397611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14570973978198586041000945201169037830884950054332697195551653542199656411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656423513918638140625 : Int) * (1898933636564756691147208405333801822510149797873 : Int) * (14570973978198586041000945201169037830884950054332697195551653542199656411 : Int) = (5044371963541649086551640951400944702633429642914994868357272299890625 : Int) * 1098243477054310655470801 * 13267526083815763927285280489006042512500599397611 := rfl
  have hBridge23 : ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH3) = N3.frac (5044371963541649086551640951400944702633429642914994868357272299890625) (14570973978198586041000945201169037830884950054332697195551653542199656411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14570973978198586041000945201169037830884950054332697195551653542199656411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72854869890992930205004726005845189154424750271663485977758267710998282055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14570973978198586041000945201169037830884950054332697195551653542199656411 + (5044371963541649086551640951400944702633429642914994868357272299890625 : Int) * 5) * (72854869890992930205004726005845189154424750271663485977758267710998282055 : Int) = (14596195838016294286433703405926042554398117202547272169893439903699109536 : Int) * 5 * 14570973978198586041000945201169037830884950054332697195551653542199656411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH3)) = N3.frac (14596195838016294286433703405926042554398117202547272169893439903699109536) (72854869890992930205004726005845189154424750271663485977758267710998282055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72854869890992930205004726005845189154424750271663485977758267710998282055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72854869890992930205004726005845189154424750271663485977758267710998282055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14596195838016294286433703405926042554398117202547272169893439903699109536 : Int) * 72854869890992930205004726005845189154424750271663485977758267710998282055 = (14596195838016294286433703405926042554398117202547272169893439903699109536 : Int) * 72854869890992930205004726005845189154424750271663485977758267710998282055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH3)) = q11EdgeS001G019082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 2 3 q11EdgeS001G019082P02LogH3 q11EdgeS001G019082P02LogH2 q11EdgeS001G019082P02LogH3_exact hBridge32
theorem q11EdgeS001G019082P02LogH1_exact : hsum (q11EdgeS001G019082P02LogY ^ 2) 1 5 = q11EdgeS001G019082P02LogH1 := by
  have hBridge1 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt2 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge6 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge8 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogH1 = N3.frac (16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211) (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P02LogH2 = N3.frac (14596195838016294286433703405926042554398117202547272169893439903699109536) (72854869890992930205004726005845189154424750271663485977758267710998282055) := rfl
  have hInt19 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72854869890992930205004726005845189154424750271663485977758267710998282055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16002477125884696477756492665888839268319508746612405329742356662421678447594828566777499642955211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656423513918638140625 : Int) * (14596195838016294286433703405926042554398117202547272169893439903699109536 : Int) * (16002477125884696477756492665888839268319508746612405329742356662421678447594828566777499642955211 : Int) = (7754735567573569124888739782982478287938873887642653817812863416891097797222449802323849300000 : Int) * 1098243477054310655470801 * 72854869890992930205004726005845189154424750271663485977758267710998282055 := rfl
  have hBridge23 : ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH2) = N3.frac (7754735567573569124888739782982478287938873887642653817812863416891097797222449802323849300000) (16002477125884696477756492665888839268319508746612405329742356662421678447594828566777499642955211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16002477125884696477756492665888839268319508746612405329742356662421678447594828566777499642955211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16002477125884696477756492665888839268319508746612405329742356662421678447594828566777499642955211 + (7754735567573569124888739782982478287938873887642653817812863416891097797222449802323849300000 : Int) * 3) * (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 : Int) = (16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211 : Int) * 3 * 16002477125884696477756492665888839268319508746612405329742356662421678447594828566777499642955211 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH2)) = N3.frac (16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211) (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211 : Int) * 48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 = (16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211 : Int) * 48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH2)) = q11EdgeS001G019082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 1 4 q11EdgeS001G019082P02LogH2 q11EdgeS001G019082P02LogH1 q11EdgeS001G019082P02LogH2_exact hBridge32
theorem q11EdgeS001G019082P02LogH0_exact : hsum (q11EdgeS001G019082P02LogY ^ 2) 0 6 = q11EdgeS001G019082P02LogH0 := by
  have hBridge1 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt2 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge6 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge8 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P02LogH0 = N3.frac (17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636) (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P02LogH1 = N3.frac (16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211) (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633) := rfl
  have hInt19 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2656423513918638140625 : Int) * (16025741332587417185131158885237786703183325368275333291195795252672351740986495916184471190855211 : Int) * (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) = (14190385367954341786142666364968194796500408531939552799153677311202959427832048277638907576178917179414117845544015625 : Int) * 1098243477054310655470801 * 48007431377654089433269477997666517804958526239837215989227069987265035342784485700332498928865633 := rfl
  have hBridge23 : ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH1) = N3.frac (14190385367954341786142666364968194796500408531939552799153677311202959427832048277638907576178917179414117845544015625) (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 + (14190385367954341786142666364968194796500408531939552799153677311202959427832048277638907576178917179414117845544015625 : Int) * 1) * (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) = (17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636 : Int) * 1 * 17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH1)) = N3.frac (17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636) (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636 : Int) * 17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 = (17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636 : Int) * 17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P02LogY ^ 2) * q11EdgeS001G019082P02LogH1)) = q11EdgeS001G019082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 0 5 q11EdgeS001G019082P02LogH1 q11EdgeS001G019082P02LogH0 q11EdgeS001G019082P02LogH1_exact hBridge32
theorem q11EdgeS001G019082P02LogP0_exact : (q11EdgeS001G019082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P02LogP0 := by
  have hBridge1 : q11EdgeS001G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P02LogP1_exact : (q11EdgeS001G019082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P02LogP1 := by
  have hBridge1 : q11EdgeS001G019082P02LogP1 = N3.frac (2656423513918638140625) (1098243477054310655470801) := rfl
  have hBridge2 : q11EdgeS001G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt4 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge8 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge10 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2656423513918638140625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1 * 1098243477054310655470801 := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogP0 * (q11EdgeS001G019082P02LogY ^ 2)) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2656423513918638140625 : Int) * 1098243477054310655470801 = (2656423513918638140625 : Int) * 1098243477054310655470801 := rfl
  have hBridge19 : (q11EdgeS001G019082P02LogP0 * (q11EdgeS001G019082P02LogY ^ 2)) = q11EdgeS001G019082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 0 q11EdgeS001G019082P02LogP0 q11EdgeS001G019082P02LogP1 q11EdgeS001G019082P02LogP0_exact hBridge19
theorem q11EdgeS001G019082P02LogP2_exact : (q11EdgeS001G019082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P02LogP2 := by
  have hBridge1 : q11EdgeS001G019082P02LogP2 = N3.frac (7056585885299845083233597064660957275390625) (1206138734892342175207752771727822046590963581601) := rfl
  have hBridge2 : q11EdgeS001G019082P02LogP1 = N3.frac (2656423513918638140625) (1098243477054310655470801) := rfl
  have hBridge3 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt4 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge8 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge10 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge9.trans hBridge8
  have hInt11 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206138734892342175207752771727822046590963581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2656423513918638140625 : Int) * (2656423513918638140625 : Int) * (1206138734892342175207752771727822046590963581601 : Int) = (7056585885299845083233597064660957275390625 : Int) * 1098243477054310655470801 * 1098243477054310655470801 := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogP1 * (q11EdgeS001G019082P02LogY ^ 2)) = N3.frac (7056585885299845083233597064660957275390625) (1206138734892342175207752771727822046590963581601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1206138734892342175207752771727822046590963581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1206138734892342175207752771727822046590963581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7056585885299845083233597064660957275390625 : Int) * 1206138734892342175207752771727822046590963581601 = (7056585885299845083233597064660957275390625 : Int) * 1206138734892342175207752771727822046590963581601 := rfl
  have hBridge19 : (q11EdgeS001G019082P02LogP1 * (q11EdgeS001G019082P02LogY ^ 2)) = q11EdgeS001G019082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 1 q11EdgeS001G019082P02LogP1 q11EdgeS001G019082P02LogP2 q11EdgeS001G019082P02LogP1_exact hBridge19
theorem q11EdgeS001G019082P02LogP3_exact : (q11EdgeS001G019082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P02LogP3 := by
  have hBridge1 : q11EdgeS001G019082P02LogP3 = N3.frac (18745280673696878471191638521995408249446672197263034820556640625) (1324633998018053276454631381924457984625904550393881563231968503836332401) := rfl
  have hBridge2 : q11EdgeS001G019082P02LogP2 = N3.frac (7056585885299845083233597064660957275390625) (1206138734892342175207752771727822046590963581601) := rfl
  have hBridge3 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt4 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge8 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge10 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge9.trans hBridge8
  have hInt11 : (1206138734892342175207752771727822046590963581601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1324633998018053276454631381924457984625904550393881563231968503836332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7056585885299845083233597064660957275390625 : Int) * (2656423513918638140625 : Int) * (1324633998018053276454631381924457984625904550393881563231968503836332401 : Int) = (18745280673696878471191638521995408249446672197263034820556640625 : Int) * 1206138734892342175207752771727822046590963581601 * 1098243477054310655470801 := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogP2 * (q11EdgeS001G019082P02LogY ^ 2)) = N3.frac (18745280673696878471191638521995408249446672197263034820556640625) (1324633998018053276454631381924457984625904550393881563231968503836332401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1324633998018053276454631381924457984625904550393881563231968503836332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1324633998018053276454631381924457984625904550393881563231968503836332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18745280673696878471191638521995408249446672197263034820556640625 : Int) * 1324633998018053276454631381924457984625904550393881563231968503836332401 = (18745280673696878471191638521995408249446672197263034820556640625 : Int) * 1324633998018053276454631381924457984625904550393881563231968503836332401 := rfl
  have hBridge19 : (q11EdgeS001G019082P02LogP2 * (q11EdgeS001G019082P02LogY ^ 2)) = q11EdgeS001G019082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 2 q11EdgeS001G019082P02LogP2 q11EdgeS001G019082P02LogP3 q11EdgeS001G019082P02LogP2_exact hBridge19
theorem q11EdgeS001G019082P02LogP4_exact : (q11EdgeS001G019082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P02LogP4 := by
  have hBridge1 : q11EdgeS001G019082P02LogP4 = N3.frac (49795404356612998389155609482467249591757294263472377075451993426141798496246337890625) (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201) := rfl
  have hBridge2 : q11EdgeS001G019082P02LogP3 = N3.frac (18745280673696878471191638521995408249446672197263034820556640625) (1324633998018053276454631381924457984625904550393881563231968503836332401) := rfl
  have hBridge3 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt4 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge8 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge10 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge9.trans hBridge8
  have hInt11 : (1324633998018053276454631381924457984625904550393881563231968503836332401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18745280673696878471191638521995408249446672197263034820556640625 : Int) * (2656423513918638140625 : Int) * (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 : Int) = (49795404356612998389155609482467249591757294263472377075451993426141798496246337890625 : Int) * 1324633998018053276454631381924457984625904550393881563231968503836332401 * 1098243477054310655470801 := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogP3 * (q11EdgeS001G019082P02LogY ^ 2)) = N3.frac (49795404356612998389155609482467249591757294263472377075451993426141798496246337890625) (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49795404356612998389155609482467249591757294263472377075451993426141798496246337890625 : Int) * 1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 = (49795404356612998389155609482467249591757294263472377075451993426141798496246337890625 : Int) * 1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 := rfl
  have hBridge19 : (q11EdgeS001G019082P02LogP3 * (q11EdgeS001G019082P02LogY ^ 2)) = q11EdgeS001G019082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 3 q11EdgeS001G019082P02LogP3 q11EdgeS001G019082P02LogP4 q11EdgeS001G019082P02LogP3_exact hBridge19
theorem q11EdgeS001G019082P02LogP5_exact : (q11EdgeS001G019082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P02LogP5 := by
  have hBridge1 : q11EdgeS001G019082P02LogP5 = N3.frac (132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625) (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001) := rfl
  have hBridge2 : q11EdgeS001G019082P02LogP4 = N3.frac (49795404356612998389155609482467249591757294263472377075451993426141798496246337890625) (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201) := rfl
  have hBridge3 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt4 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge8 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge10 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge9.trans hBridge8
  have hInt11 : (1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49795404356612998389155609482467249591757294263472377075451993426141798496246337890625 : Int) * (2656423513918638140625 : Int) * (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 : Int) = (132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625 : Int) * 1454770647807699679796044787808076297119955340601127757249305151129243495235893506070681785723201 * 1098243477054310655470801 := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogP4 * (q11EdgeS001G019082P02LogY ^ 2)) = N3.frac (132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625) (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625 : Int) * 1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 = (132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625 : Int) * 1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 := rfl
  have hBridge19 : (q11EdgeS001G019082P02LogP4 * (q11EdgeS001G019082P02LogY ^ 2)) = q11EdgeS001G019082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 4 q11EdgeS001G019082P02LogP4 q11EdgeS001G019082P02LogP5 q11EdgeS001G019082P02LogP4_exact hBridge19
theorem q11EdgeS001G019082P02LogP6_exact : (q11EdgeS001G019082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P02LogP6 := by
  have hBridge1 : q11EdgeS001G019082P02LogP6 = N3.frac (351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625) (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801) := rfl
  have hBridge2 : q11EdgeS001G019082P02LogP5 = N3.frac (132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625) (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001) := rfl
  have hBridge3 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hInt4 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge8 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge10 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge9.trans hBridge8
  have hInt11 : (1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132277683017993363632213074507991792326746060173177750617710093772566596969977439250984229147434234619140625 : Int) * (2656423513918638140625 : Int) * (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 : Int) = (351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625 : Int) * 1597692374564880071153112838021595197013155159477891335121856281555433162880933937646335894738716328440656750406923754001 * 1098243477054310655470801 := rfl
  have hBridge15 : (q11EdgeS001G019082P02LogP5 * (q11EdgeS001G019082P02LogY ^ 2)) = N3.frac (351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625) (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625 : Int) * 1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 = (351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625 : Int) * 1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 := rfl
  have hBridge19 : (q11EdgeS001G019082P02LogP5 * (q11EdgeS001G019082P02LogY ^ 2)) = q11EdgeS001G019082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02LogY ^ 2) 5 q11EdgeS001G019082P02LogP5 q11EdgeS001G019082P02LogP6 q11EdgeS001G019082P02LogP5_exact hBridge19
def q11EdgeS001G019082P02LogPositive : QI := ⟨((354002196833 : Rat) / 274877906944), ((708004393667 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P02LogPositive_exact : logPos q11EdgeS001G019082P02LogArgument q11EdgeS001G019082P02LogK = q11EdgeS001G019082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P02LogArgument q11EdgeS001G019082P02LogK q11EdgeS001G019082P02LogDown q11EdgeS001G019082P02LogUp q11EdgeS001G019082P02LogY q11EdgeS001G019082P02LogH0 q11EdgeS001G019082P02LogP6 q11EdgeS001G019082P02LogPositive
    q11EdgeS001G019082P02LogDown_exact q11EdgeS001G019082P02LogUp_exact q11EdgeS001G019082P02LogY_exact q11EdgeS001G019082P02LogH0_exact q11EdgeS001G019082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P02LogDown = N3.frac (498215310263) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G019082P02LogUp = N3.frac (996430620527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P02LogY = N3.frac (-51540503625) (1047971124151) := rfl
  have hBridge7 : q11EdgeS001G019082P02LogH0 = N3.frac (17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636) (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011) := rfl
  have hBridge8 : q11EdgeS001G019082P02LogP6 = N3.frac (351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625) (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498215310263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498215310262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047971124151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047971124150 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51540503625 : Int) * 1 < (0 : Int) * 1047971124151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51540503624 rfl
  have hBridge16 : q11EdgeS001G019082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082P02LogY) = N3.frac (51540503625) (1047971124151) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51540503625) (1047971124151))
  have hInt18 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51540503625 : Int) * (17588806505581635124470383884602515361941207162788744239139572774420967751118105362387333749702058530026638372321705309636 : Int) * (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 : Int) = (-906535945460353847866193146809497524696248974810589237566571017460995195652510807233256313780603790336800126375210952177476005430500 : Int) * 1047971124151 * 17574616120213680782684241218237547167144706754256804686340419097109764791690273314109694842125879612847224254476161294011 := rfl
  have hBridge22 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0) = N3.frac (-906535945460353847866193146809497524696248974810589237566571017460995195652510807233256313780603790336800126375210952177476005430500) (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-906535945460353847866193146809497524696248974810589237566571017460995195652510807233256313780603790336800126375210952177476005430500 : Int) * (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 : Int) = (-1813071890920707695732386293618995049392497949621178475133142034921990391305021614466512627561207580673600252750421904354952010861000 : Int) * 1 * 18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) = N3.frac (-1813071890920707695732386293618995049392497949621178475133142034921990391305021614466512627561207580673600252750421904354952010861000) (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1838828012523714831691707260739608942753830389500396798714702156317516042952393371905944333103487763204276237504115498457698900410317092757779037404772468951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51540503625 : Int) * (351385547535673698004402457334736018667617379829945371843367741639953928287967594980327448441147289428641670383512973785400390625 : Int) * (1838828012523714831691707260739608942753830389500396798714702156317516042952393371905944333103487763204276237504115498457698900410317092757779037404772468951 : Int) = (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625 : Int) * 1047971124151 * 1754655228705291971534521186900466776155045953633532425189263860016373122977309277785377827030562066634444180966110691358912085840183290962424801 := rfl
  have hBridge32 : ((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) = N3.frac (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625) (1838828012523714831691707260739608942753830389500396798714702156317516042952393371905944333103487763204276237504115498457698900410317092757779037404772468951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047971124151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51540503625 : Int) * (-51540503625 : Int) * (1098243477054310655470801 : Int) = (2656423513918638140625 : Int) * 1047971124151 * 1047971124151 := rfl
  have hBridge37 : (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) = N3.frac (2656423513918638140625) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082P02LogY ^ 2) = (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogY) := pow_two q11EdgeS001G019082P02LogY
  have hBridge39 : (q11EdgeS001G019082P02LogY ^ 2) = N3.frac (2656423513918638140625) (1098243477054310655470801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1098243477054310655470801 - (2656423513918638140625 : Int) * 1) * (1098243477054310655470801 : Int) = (1095587053540392017330176 : Int) * 1 * 1098243477054310655470801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2)) = N3.frac (1095587053540392017330176) (1098243477054310655470801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1838828012523714831691707260739608942753830389500396798714702156317516042952393371905944333103487763204276237504115498457698900410317092757779037404772468951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1098243477054310655470801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1834380268400870647298988515875025488800345900967826196079796109817742129932371786508991194639547387266785166010255353838774574885565278743899922073256984576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1095587053540392017330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625 : Int) * 1098243477054310655470801 * (1834380268400870647298988515875025488800345900967826196079796109817742129932371786508991194639547387266785166010255353838774574885565278743899922073256984576 : Int) = (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625 : Int) * 1838828012523714831691707260739608942753830389500396798714702156317516042952393371905944333103487763204276237504115498457698900410317092757779037404772468951 * (1095587053540392017330176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))) = N3.frac (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625) (1834380268400870647298988515875025488800345900967826196079796109817742129932371786508991194639547387266785166010255353838774574885565278743899922073256984576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1834380268400870647298988515875025488800345900967826196079796109817742129932371786508991194639547387266785166010255353838774574885565278743899922073256984576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625 : Int) * (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) = (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625 : Int) * 1 * 1834380268400870647298988515875025488800345900967826196079796109817742129932371786508991194639547387266785166010255353838774574885565278743899922073256984576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2)))) = N3.frac (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625) (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G019082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G019082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G019082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((996430620527 : Int) * 549755813888 - (498215310263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G019082P02LogUp - q11EdgeS001G019082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996430620526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498215310263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (996430620526 : Int) = (1 : Int) * 1099511627776 * (498215310263 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082P02LogUp - q11EdgeS001G019082P02LogDown) / q11EdgeS001G019082P02LogDown) = N3.frac (1) (996430620526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1813071890920707695732386293618995049392497949621178475133142034921990391305021614466512627561207580673600252750421904354952010861000 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 - (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625 : Int) * 18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661) * (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) = (-90289913219578435280640078330659575929586282313968758240515930228251854213646410403427600701108961364885727549972297778143221549464833185171638346730403625 : Int) * 18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) = N3.frac (-90289913219578435280640078330659575929586282313968758240515930228251854213646410403427600701108961364885727549972297778143221549464833185171638346730403625) (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-90289913219578435280640078330659575929586282313968758240515930228251854213646410403427600701108961364885727549972297778143221549464833185171638346730403625 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288) * (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 : Int) = (563242720554962535103604054782163989016182816407923981645764769264538746953172308229513276953498157181942058317090033304015967935846810602420340639959489639163001084024771 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) + ((q11EdgeS001G019082P02LogK : Rat) * L2.lo)) = N3.frac (563242720554962535103604054782163989016182816407923981645764769264538746953172308229513276953498157181942058317090033304015967935846810602420340639959489639163001084024771) (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1813071890920707695732386293618995049392497949621178475133142034921990391305021614466512627561207580673600252750421904354952010861000 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 + (18110588086535000048813060118219869608556401235238301321045068020202108885758983872966098660067952469955830191227505565620958805084228515625 : Int) * 18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661) * (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) = (-90289913219578399059463905260659478303466045874229541127713459751649212123510369999209829183141215432688407414067357866482839094453701943254028178273372375 : Int) * 18417690212022617204159069804748852027709523830147746111685413955466588643786856068399973233430224528525198263783375644915902493759661 * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) = N3.frac (-90289913219578399059463905260659478303466045874229541127713459751649212123510369999209829183141215432688407414067357866482839094453701943254028178273372375) (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996430620526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-90289913219578399059463905260659478303466045874229541127713459751649212123510369999209829183141215432688407414067357866482839094453701943254028178273372375 : Int) * 996430620526 + (1 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288) * (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) = (-90289913218657923398332310242137992805363617656599802182105113821202084660191667469513834531115766425155512132636635007953494167926903864638492607899011287 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 * 996430620526 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) + ((q11EdgeS001G019082P02LogUp - q11EdgeS001G019082P02LogDown) / q11EdgeS001G019082P02LogDown)) = N3.frac (-90289913218657923398332310242137992805363617656599802182105113821202084660191667469513834531115766425155512132636635007953494167926903864638492607899011287) (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-90289913218657923398332310242137992805363617656599802182105113821202084660191667469513834531115766425155512132636635007953494167926903864638492607899011287 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288) * (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 : Int) = (563242720555401469374530601049159635383981456264855659248156566477147845268189311786590450329546038654643706367386440125007728450844380961827727569336548439261372552603709 : Int) * 917190134200435323649494257937512744400172950483913098039898054908871064966185893254495597319773693633392583005127676919387287442782639371949961036628492288 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) + ((q11EdgeS001G019082P02LogUp - q11EdgeS001G019082P02LogDown) / q11EdgeS001G019082P02LogDown)) + ((q11EdgeS001G019082P02LogK : Rat) * L2.hi)) = N3.frac (563242720555401469374530601049159635383981456264855659248156566477147845268189311786590450329546038654643706367386440125007728450844380961827727569336548439261372552603709) (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416008787332 : Int) * 437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 ≤ (563242720554962535103604054782163989016182816407923981645764769264538746953172308229513276953498157181942058317090033304015967935846810602420340639959489639163001084024771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61875652678858263272807714347307042741982815019348400200658991903094913665865421450434529558685876982090884201026550996666845854409191424807350960110200089328511715639296 rfl
  have hInt115 : (563242720554962535103604054782163989016182816407923981645764769264538746953172308229513276953498157181942058317090033304015967935846810602420340639959489639163001084024771 : Int) * 1099511627776 < ((1416008787332 : Int)+1) * 437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375474684445220164828490740861238997030133345604160576754706215248733406344408461059987031358106846498797760496700498315632542765386912706867397001233799910671488284360703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) + ((q11EdgeS001G019082P02LogK : Rat) * L2.lo))) = N3.frac (1416008787332) 1099511627776 := root129_rdn_cert (1416008787332 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416008787334 : Int)-1) * 437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 < (563242720555401469374530601049159635383981456264855659248156566477147845268189311786590450329546038654643706367386440125007728450844380961827727569336548439261372552603709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107138650267898512925668702102305501863607251820085287391223025083230999815496562491388496408394309680461222535859552213310103791718444731168877966192002433272269645021183 rfl
  have hInt119 : (563242720555401469374530601049159635383981456264855659248156566477147845268189311786590450329546038654643706367386440125007728450844380961827727569336548439261372552603709 : Int) * 1099511627776 ≤ (1416008787334 : Int) * 437350337124078428101298455208546039772116160623508976955365207151828320010273882510421560916792723480888644697727049312299388619796104131674747961344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330211686856179915175629753106240537908508908803423689564142182068597320194777320019033064508398413800427422161867497098989284828077659400505869995151997566727730354978816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) + ((q11EdgeS001G019082P02LogUp - q11EdgeS001G019082P02LogDown) / q11EdgeS001G019082P02LogDown)) + ((q11EdgeS001G019082P02LogK : Rat) * L2.hi))) = N3.frac (1416008787334) 1099511627776 := root129_rup_cert (1416008787334 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082P02LogPositive.lo = N3.frac (354002196833) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G019082P02LogPositive.hi = N3.frac (708004393667) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416008787332 : Int) * 274877906944 = (354002196833 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) + ((q11EdgeS001G019082P02LogK : Rat) * L2.lo))) = q11EdgeS001G019082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416008787334 : Int) * 549755813888 = (708004393667 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082P02LogY * q11EdgeS001G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P02LogY) * q11EdgeS001G019082P02LogP6) / ((1 : Rat) - (q11EdgeS001G019082P02LogY ^ 2))))) + ((q11EdgeS001G019082P02LogUp - q11EdgeS001G019082P02LogDown) / q11EdgeS001G019082P02LogDown)) + ((q11EdgeS001G019082P02LogK : Rat) * L2.hi))) = q11EdgeS001G019082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082P02LogValue : QI := ⟨((354002196833 : Rat) / 274877906944), ((708004393667 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P02LogValue_exact : logI q11EdgeS001G019082P02LogArgument = q11EdgeS001G019082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P02LogArgument q11EdgeS001G019082P02LogK q11EdgeS001G019082P02LogPositive q11EdgeS001G019082P02LogValue q11EdgeS001G019082P02LogK_exact q11EdgeS001G019082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P02LogArgument = N3.frac (355481380256652100723305190074918072955961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (355481380256652100723305190074918072955961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355481380256652100723305190074918072955960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P02LogPositive.lo = N3.frac (354002196833) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G019082P02LogPositive.hi = N3.frac (708004393667) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G019082P02LogValue.lo = N3.frac (354002196833) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G019082P02LogValue.hi = N3.frac (708004393667) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354002196833 : Int) * 274877906944 = (354002196833 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G019082P02LogPositive.lo = q11EdgeS001G019082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708004393667 : Int) * 549755813888 = (708004393667 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G019082P02LogPositive.hi = q11EdgeS001G019082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P02AtanMagnitude : Rat := ((595326245768067472469 : Rat) / 32680902012500000000)
def q11EdgeS001G019082P02AtanReduced : Rat := ((32680902012500000000 : Rat) / 595326245768067472469)
def q11EdgeS001G019082P02AtanRatio : Rat := ((32680902012500000000 : Rat) / 595326245768067472469)
def q11EdgeS001G019082P02AtanDown : Rat := ((60358554699 : Rat) / 1099511627776)
def q11EdgeS001G019082P02AtanUp : Rat := ((15089638675 : Rat) / 274877906944)
def q11EdgeS001G019082P02AtanIndex : Nat := 0
theorem q11EdgeS001G019082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P02AtanArgument = q11EdgeS001G019082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P02AtanArgument = N3.frac (595326245768067472469) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (595326245768067472469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595326245768067472469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P02AtanMagnitude = N3.frac (595326245768067472469) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595326245768067472469 : Int) * 32680902012500000000 = (595326245768067472469 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082P02AtanArgument = q11EdgeS001G019082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P02AtanMagnitude = q11EdgeS001G019082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P02AtanMagnitude = N3.frac (595326245768067472469) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (595326245768067472469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562645343755567472468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (595326245768067472469 : Int) = (32680902012500000000 : Int) * 1 * (595326245768067472469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P02AtanMagnitude) = N3.frac (32680902012500000000) (595326245768067472469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P02AtanReduced = N3.frac (32680902012500000000) (595326245768067472469) := rfl
  have hInt14 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 595326245768067472469 = (32680902012500000000 : Int) * 595326245768067472469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P02AtanMagnitude) = q11EdgeS001G019082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P02AtanIndex_exact : atIdx q11EdgeS001G019082P02AtanReduced = q11EdgeS001G019082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P02AtanReduced = N3.frac (32680902012500000000) (595326245768067472469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595326245768067472469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595326245768067472468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 595326245768067472469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333879029668067472468 rfl
  have hBridge13 : q11EdgeS001G019082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P02AtanIndex]
theorem q11EdgeS001G019082P02AtanRatio_exact : (q11EdgeS001G019082P02AtanReduced - (q11EdgeS001G019082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P02AtanReduced * ((q11EdgeS001G019082P02AtanIndex : Rat) / 4)) = q11EdgeS001G019082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P02AtanReduced = N3.frac (32680902012500000000) (595326245768067472469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 595326245768067472469) * (595326245768067472469 : Int) = (32680902012500000000 : Int) * 595326245768067472469 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P02AtanReduced - ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (595326245768067472469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595326245768067472469 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P02AtanReduced * ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P02AtanReduced * ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (595326245768067472469 : Int) = (32680902012500000000 : Int) * 595326245768067472469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P02AtanReduced - ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P02AtanReduced * ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (595326245768067472469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P02AtanRatio = N3.frac (32680902012500000000) (595326245768067472469) := rfl
  have hInt35 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595326245768067472469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 595326245768067472469 = (32680902012500000000 : Int) * 595326245768067472469 := rfl
  have hBridge38 : ((q11EdgeS001G019082P02AtanReduced - ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P02AtanReduced * ((q11EdgeS001G019082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P02AtanDown_exact : rdn q11EdgeS001G019082P02AtanRatio = q11EdgeS001G019082P02AtanDown := by
  have hBridge1 : q11EdgeS001G019082P02AtanRatio = N3.frac (32680902012500000000) (595326245768067472469) := rfl
  have hInt2 : 0 < (595326245768067472469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60358554699 : Int) * 595326245768067472469 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9611494657186918169 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((60358554699 : Int)+1) * 595326245768067472469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585714751110880554299 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P02AtanRatio) = N3.frac (60358554699) 1099511627776 := root129_rdn_cert (60358554699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60358554699 : Int) * 1099511627776 = (60358554699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P02AtanRatio) = q11EdgeS001G019082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P02AtanUp_exact : rup q11EdgeS001G019082P02AtanRatio = q11EdgeS001G019082P02AtanUp := by
  have hBridge1 : q11EdgeS001G019082P02AtanRatio = N3.frac (32680902012500000000) (595326245768067472469) := rfl
  have hInt2 : 0 < (595326245768067472469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60358554700 : Int)-1) * 595326245768067472469 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9611494657186918168 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (60358554700 : Int) * 595326245768067472469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585714751110880554300 rfl
  have hBridge5 : (rup q11EdgeS001G019082P02AtanRatio) = N3.frac (60358554700) 1099511627776 := root129_rup_cert (60358554700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P02AtanUp = N3.frac (15089638675) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60358554700 : Int) * 274877906944 = (15089638675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P02AtanRatio) = q11EdgeS001G019082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P02AtanH0 : Rat := ((993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G019082P02AtanH1 : Rat := ((820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G019082P02AtanH2 : Rat := ((135755062444163153553529436173956996949524613882184442109419831049941864677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G019082P02AtanH3 : Rat := ((16038929648607662606470831879400670737052123702615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G019082P02AtanH4 : Rat := ((13265395619632751346942527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P02AtanP1 : Rat := ((3643155125352174980601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082P02AtanP2 : Rat := ((13272579267379821796070644677211314726321201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082P02AtanP3 : Rat := ((48354065184597813443956197550966388220407514489824999586270021801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082P02AtanP4 : Rat := ((176161360408880687080508145816927936821122577482442758923611255199354358078715022082401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082P02AtanP5 : Rat := ((641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082P02AtanP6 : Rat := ((2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082P02AtanH6_exact : hsum (-q11EdgeS001G019082P02AtanDown ^ 2) 6 0 = q11EdgeS001G019082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge8 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (-3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P02AtanH5_exact : hsum (-q11EdgeS001G019082P02AtanDown ^ 2) 5 1 = q11EdgeS001G019082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge8 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (-3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3643155125352174980601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH6)) = q11EdgeS001G019082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P02AtanDown ^ 2) 5 0 q11EdgeS001G019082P02AtanH6 q11EdgeS001G019082P02AtanH5 q11EdgeS001G019082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59bf68be4d0c024c : q11EdgeS001G019082P02AtanH4 = N3.frac (13265395619632751346942527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanH4_exact : hsum (-q11EdgeS001G019082P02AtanDown ^ 2) 4 2 = q11EdgeS001G019082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge8 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (-3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P02AtanH4 = N3.frac (13265395619632751346942527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59bf68be4d0c024c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3643155125352174980601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3643155125352174980601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH5) = N3.frac (-3643155125352174980601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3643155125352174980601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265395619632751346942527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH5)) = N3.frac (13265395619632751346942527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265395619632751346942527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265395619632751346942527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH5)) = q11EdgeS001G019082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P02AtanDown ^ 2) 4 1 q11EdgeS001G019082P02AtanH5 q11EdgeS001G019082P02AtanH4 q11EdgeS001G019082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17c6f1fc77e3c209 : q11EdgeS001G019082P02AtanH3 = N3.frac (16038929648607662606470831879400670737052123702615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanH3_exact : hsum (-q11EdgeS001G019082P02AtanDown ^ 2) 3 3 = q11EdgeS001G019082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge8 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (-3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P02AtanH3 = N3.frac (16038929648607662606470831879400670737052123702615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17c6f1fc77e3c209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P02AtanH4 = N3.frac (13265395619632751346942527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59bf68be4d0c024c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3643155125352174980601 : Int) * (13265395619632751346942527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5369766004609927681385897211206068451876324303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH4) = N3.frac (-5369766004609927681385897211206068451876324303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5369766004609927681385897211206068451876324303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16038929648607662606470831879400670737052123702615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH4)) = N3.frac (16038929648607662606470831879400670737052123702615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16038929648607662606470831879400670737052123702615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16038929648607662606470831879400670737052123702615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH4)) = q11EdgeS001G019082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P02AtanDown ^ 2) 3 2 q11EdgeS001G019082P02AtanH4 q11EdgeS001G019082P02AtanH3 q11EdgeS001G019082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_923fad73074b1c7d : q11EdgeS001G019082P02AtanH2 = N3.frac (135755062444163153553529436173956996949524613882184442109419831049941864677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanH2_exact : hsum (-q11EdgeS001G019082P02AtanDown ^ 2) 2 4 = q11EdgeS001G019082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge8 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (-3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P02AtanH2 = N3.frac (135755062444163153553529436173956996949524613882184442109419831049941864677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_923fad73074b1c7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P02AtanH3 = N3.frac (16038929648607662606470831879400670737052123702615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17c6f1fc77e3c209
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3643155125352174980601 : Int) * (16038929648607662606470831879400670737052123702615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-58432308754487964876894276649545753838329235447643533188769289917971615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH3) = N3.frac (-58432308754487964876894276649545753838329235447643533188769289917971615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-58432308754487964876894276649545753838329235447643533188769289917971615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135755062444163153553529436173956996949524613882184442109419831049941864677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH3)) = N3.frac (135755062444163153553529436173956996949524613882184442109419831049941864677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135755062444163153553529436173956996949524613882184442109419831049941864677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135755062444163153553529436173956996949524613882184442109419831049941864677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH3)) = q11EdgeS001G019082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P02AtanDown ^ 2) 2 3 q11EdgeS001G019082P02AtanH3 q11EdgeS001G019082P02AtanH2 q11EdgeS001G019082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3813883cc2c0d364 : q11EdgeS001G019082P02AtanH1 = N3.frac (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanH1_exact : hsum (-q11EdgeS001G019082P02AtanDown ^ 2) 1 5 = q11EdgeS001G019082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge8 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (-3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P02AtanH1 = N3.frac (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3813883cc2c0d364
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P02AtanH2 = N3.frac (135755062444163153553529436173956996949524613882184442109419831049941864677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_923fad73074b1c7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3643155125352174980601 : Int) * (135755062444163153553529436173956996949524613882184442109419831049941864677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-494576751535957555687463429483905038365915736440633443536328989465618771769446993279800242130877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH2) = N3.frac (-494576751535957555687463429483905038365915736440633443536328989465618771769446993279800242130877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-494576751535957555687463429483905038365915736440633443536328989465618771769446993279800242130877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH2)) = N3.frac (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH2)) = q11EdgeS001G019082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P02AtanDown ^ 2) 1 4 q11EdgeS001G019082P02AtanH2 q11EdgeS001G019082P02AtanH1 q11EdgeS001G019082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_171a0a449a37b259 : q11EdgeS001G019082P02AtanH0 = N3.frac (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanH0_exact : hsum (-q11EdgeS001G019082P02AtanDown ^ 2) 0 6 = q11EdgeS001G019082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge8 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (-3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P02AtanH0 = N3.frac (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_171a0a449a37b259
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P02AtanH1 = N3.frac (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3813883cc2c0d364
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3643155125352174980601 : Int) * (820871278574942509055020966586825849006943493897989416099002032043157738110238270779001002744189129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-996853801931564941684068995484796875013828670978684016178221448303671230836660342657803815646238050861743493090350028843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH1) = N3.frac (-996853801931564941684068995484796875013828670978684016178221448303671230836660342657803815646238050861743493090350028843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-996853801931564941684068995484796875013828670978684016178221448303671230836660342657803815646238050861743493090350028843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH1)) = N3.frac (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P02AtanDown ^ 2)) * q11EdgeS001G019082P02AtanH1)) = q11EdgeS001G019082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P02AtanDown ^ 2) 0 5 q11EdgeS001G019082P02AtanH1 q11EdgeS001G019082P02AtanH0 q11EdgeS001G019082P02AtanH1_exact hBridge33
theorem q11EdgeS001G019082P02AtanP0_exact : (q11EdgeS001G019082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31d7e8464c0c8d62 : q11EdgeS001G019082P02AtanP1 = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanP1_exact : (q11EdgeS001G019082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P02AtanP1 = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31d7e8464c0c8d62
  have hBridge2 : q11EdgeS001G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge10 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3643155125352174980601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02AtanP0 * (q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3643155125352174980601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3643155125352174980601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P02AtanP0 * (q11EdgeS001G019082P02AtanDown ^ 2)) = q11EdgeS001G019082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02AtanDown ^ 2) 0 q11EdgeS001G019082P02AtanP0 q11EdgeS001G019082P02AtanP1 q11EdgeS001G019082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b734753d1ec60bf3 : q11EdgeS001G019082P02AtanP2 = N3.frac (13272579267379821796070644677211314726321201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanP2_exact : (q11EdgeS001G019082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P02AtanP2 = N3.frac (13272579267379821796070644677211314726321201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b734753d1ec60bf3
  have hBridge2 : q11EdgeS001G019082P02AtanP1 = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31d7e8464c0c8d62
  have hBridge3 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge10 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3643155125352174980601 : Int) * (3643155125352174980601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13272579267379821796070644677211314726321201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02AtanP1 * (q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (13272579267379821796070644677211314726321201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13272579267379821796070644677211314726321201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13272579267379821796070644677211314726321201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P02AtanP1 * (q11EdgeS001G019082P02AtanDown ^ 2)) = q11EdgeS001G019082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02AtanDown ^ 2) 1 q11EdgeS001G019082P02AtanP1 q11EdgeS001G019082P02AtanP2 q11EdgeS001G019082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9925a9d454b2df98 : q11EdgeS001G019082P02AtanP3 = N3.frac (48354065184597813443956197550966388220407514489824999586270021801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanP3_exact : (q11EdgeS001G019082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P02AtanP3 = N3.frac (48354065184597813443956197550966388220407514489824999586270021801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9925a9d454b2df98
  have hBridge2 : q11EdgeS001G019082P02AtanP2 = N3.frac (13272579267379821796070644677211314726321201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b734753d1ec60bf3
  have hBridge3 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge10 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13272579267379821796070644677211314726321201 : Int) * (3643155125352174980601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48354065184597813443956197550966388220407514489824999586270021801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02AtanP2 * (q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (48354065184597813443956197550966388220407514489824999586270021801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48354065184597813443956197550966388220407514489824999586270021801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48354065184597813443956197550966388220407514489824999586270021801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P02AtanP2 * (q11EdgeS001G019082P02AtanDown ^ 2)) = q11EdgeS001G019082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02AtanDown ^ 2) 2 q11EdgeS001G019082P02AtanP2 q11EdgeS001G019082P02AtanP3 q11EdgeS001G019082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ce0ce7457f475e9a : q11EdgeS001G019082P02AtanP4 = N3.frac (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanP4_exact : (q11EdgeS001G019082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P02AtanP4 = N3.frac (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce0ce7457f475e9a
  have hBridge2 : q11EdgeS001G019082P02AtanP3 = N3.frac (48354065184597813443956197550966388220407514489824999586270021801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9925a9d454b2df98
  have hBridge3 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge10 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48354065184597813443956197550966388220407514489824999586270021801 : Int) * (3643155125352174980601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02AtanP3 * (q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P02AtanP3 * (q11EdgeS001G019082P02AtanDown ^ 2)) = q11EdgeS001G019082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02AtanDown ^ 2) 3 q11EdgeS001G019082P02AtanP3 q11EdgeS001G019082P02AtanP4 q11EdgeS001G019082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89ef36cd33a77353 : q11EdgeS001G019082P02AtanP5 = N3.frac (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanP5_exact : (q11EdgeS001G019082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P02AtanP5 = N3.frac (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89ef36cd33a77353
  have hBridge2 : q11EdgeS001G019082P02AtanP4 = N3.frac (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce0ce7457f475e9a
  have hBridge3 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge10 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176161360408880687080508145816927936821122577482442758923611255199354358078715022082401 : Int) * (3643155125352174980601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02AtanP4 * (q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P02AtanP4 * (q11EdgeS001G019082P02AtanDown ^ 2)) = q11EdgeS001G019082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02AtanDown ^ 2) 4 q11EdgeS001G019082P02AtanP4 q11EdgeS001G019082P02AtanP5 q11EdgeS001G019082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65652024d9d87358 : q11EdgeS001G019082P02AtanP6 = N3.frac (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanP6_exact : (q11EdgeS001G019082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P02AtanP6 = N3.frac (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65652024d9d87358
  have hBridge2 : q11EdgeS001G019082P02AtanP5 = N3.frac (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_89ef36cd33a77353
  have hBridge3 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60358554699 : Int) * (60358554699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3643155125352174980601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P02AtanDown ^ 2) = (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanDown) := pow_two q11EdgeS001G019082P02AtanDown
  have hBridge10 : (q11EdgeS001G019082P02AtanDown ^ 2) = N3.frac (3643155125352174980601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (641783163062625394335517864437889832363848001855764732023616225929226439766253667558083645988001858798503001 : Int) * (3643155125352174980601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P02AtanP5 * (q11EdgeS001G019082P02AtanDown ^ 2)) = N3.frac (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P02AtanP5 * (q11EdgeS001G019082P02AtanDown ^ 2)) = q11EdgeS001G019082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P02AtanDown ^ 2) 5 q11EdgeS001G019082P02AtanP5 q11EdgeS001G019082P02AtanP6 q11EdgeS001G019082P02AtanP5_exact hBridge19
def q11EdgeS001G019082P02AtanSeries : QI := ⟨((942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Rat) / (5005 * 2 ^ 520)), ((942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G019082P02AtanShifted : QI := ⟨((942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Rat) / (5005 * 2 ^ 520)), ((942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G019082P02AtanPositive : QI := ⟨((496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673 : Rat) / (95462799072265625 * 2 ^ 520)), ((496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G019082P02AtanValue : QI := ⟨((1666810793205 : Rat) / 1099511627776), ((1666810793207 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a3a4933b53247768 : q11EdgeS001G019082P02AtanSeries.lo = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_704e198b1dd12055 : q11EdgeS001G019082P02AtanSeries.hi = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanSeries_exact : atser q11EdgeS001G019082P02AtanRatio = q11EdgeS001G019082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P02AtanRatio q11EdgeS001G019082P02AtanDown q11EdgeS001G019082P02AtanUp q11EdgeS001G019082P02AtanH0 q11EdgeS001G019082P02AtanP6 q11EdgeS001G019082P02AtanSeries
    q11EdgeS001G019082P02AtanDown_exact q11EdgeS001G019082P02AtanUp_exact q11EdgeS001G019082P02AtanH0_exact q11EdgeS001G019082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P02AtanDown = N3.frac (60358554699) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P02AtanUp = N3.frac (15089638675) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G019082P02AtanH0 = N3.frac (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_171a0a449a37b259
  have hBridge7 : q11EdgeS001G019082P02AtanP6 = N3.frac (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65652024d9d87358
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60358554699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60358554699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (60358554699 : Int) * (993169349261528242075844812225674774741922901568272368423625630819845663245647199589755657197206827051960977716417434920917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (59946266492772187655668192405358774823444857062749360632427688041738034679750330370094437194982301300632019588709901855991441483738983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanH0) = N3.frac (59946266492772187655668192405358774823444857062749360632427688041738034679750330370094437194982301300632019588709901855991441483738983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60358554699 : Int) * (2338115619876334374330216395354194566155446512163952106293355631027656199160425005637895350406587871457852456522144860545015283601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (141125279534892019948624307787492762200382092441216672063723767995642448278790950578882289894753805929338768370063399870008031947021956191099 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanP6) = N3.frac (141125279534892019948624307787492762200382092441216672063723767995642448278790950578882289894753805929338768370063399870008031947021956191099) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (141125279534892019948624307787492762200382092441216672063723767995642448278790950578882289894753805929338768370063399870008031947021956191099 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (141125279534892019948624307787492762200382092441216672063723767995642448278790950578882289894753805929338768370063399870008031947021956191099 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanP6) / (13 : Rat)) = N3.frac (141125279534892019948624307787492762200382092441216672063723767995642448278790950578882289894753805929338768370063399870008031947021956191099) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((59946266492772187655668192405358774823444857062749360632427688041738034679750330370094437194982301300632019588709901855991441483738983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (141125279534892019948624307787492762200382092441216672063723767995642448278790950578882289894753805929338768370063399870008031947021956191099 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanH0) - ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanP6) / (13 : Rat))) = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((59946266492772187655668192405358774823444857062749360632427688041738034679750330370094437194982301300632019588709901855991441483738983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (141125279534892019948624307787492762200382092441216672063723767995642448278790950578882289894753805929338768370063399870008031947021956191099 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (942117661583950839295085092005191847949266422106325219182504713266025441523578050010862545022133667594031447923177650359522926349561951307212991146894860340219 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanH0) + ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanP6) / (13 : Rat))) = N3.frac (942117661583950839295085092005191847949266422106325219182504713266025441523578050010862545022133667594031447923177650359522926349561951307212991146894860340219) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15089638675 : Int) * 1099511627776 - (60358554699 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082P02AtanUp - q11EdgeS001G019082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((942117661583950839295085092005191847949266422106325219182504713266025441523578050010862545022133667594031447923177650359522926349561951307212991146894860340219 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanH0) + ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P02AtanUp - q11EdgeS001G019082P02AtanDown)) = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P02AtanSeries.lo = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a4933b53247768
  have hBridge52 : q11EdgeS001G019082P02AtanSeries.hi = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_704e198b1dd12055
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanH0) - ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanP6) / (13 : Rat))) = q11EdgeS001G019082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanH0) + ((q11EdgeS001G019082P02AtanDown * q11EdgeS001G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P02AtanUp - q11EdgeS001G019082P02AtanDown)) = q11EdgeS001G019082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_648203c83085c3c5 : q11EdgeS001G019082P02AtanShifted.lo = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c2affed3c038fe0 : q11EdgeS001G019082P02AtanShifted.hi = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanShifted_exact : atanS q11EdgeS001G019082P02AtanReduced = q11EdgeS001G019082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P02AtanReduced q11EdgeS001G019082P02AtanRatio q11EdgeS001G019082P02AtanIndex q11EdgeS001G019082P02AtanSeries q11EdgeS001G019082P02AtanShifted
    q11EdgeS001G019082P02AtanIndex_exact q11EdgeS001G019082P02AtanRatio_exact q11EdgeS001G019082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P02AtanSeries.lo = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a4933b53247768
  have hBridge5 : q11EdgeS001G019082P02AtanSeries.hi = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_704e198b1dd12055
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P02AtanSeries.lo) = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P02AtanSeries.hi) = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P02AtanShifted.lo = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_648203c83085c3c5
  have hBridge17 : q11EdgeS001G019082P02AtanShifted.hi = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2affed3c038fe0
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P02AtanSeries.lo) = q11EdgeS001G019082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P02AtanSeries.hi) = q11EdgeS001G019082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9889372a1c5ea493 : q11EdgeS001G019082P02AtanPositive.lo = N3.frac (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d85965de1184a94 : q11EdgeS001G019082P02AtanPositive.hi = N3.frac (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P02AtanPositive_exact : atanP q11EdgeS001G019082P02AtanMagnitude = q11EdgeS001G019082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P02AtanMagnitude q11EdgeS001G019082P02AtanReduced q11EdgeS001G019082P02AtanShifted q11EdgeS001G019082P02AtanPositive
    q11EdgeS001G019082P02AtanReduced_exact q11EdgeS001G019082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P02AtanMagnitude = N3.frac (595326245768067472469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (595326245768067472469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562645343755567472468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P02AtanShifted.lo = N3.frac (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_648203c83085c3c5
  have hBridge24 : q11EdgeS001G019082P02AtanShifted.hi = N3.frac (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2affed3c038fe0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (942117661599575190789416633123256742084381219466596952886542893876075522106503035563655471950835799639864225238832584149785566497153668425487829014852842671099 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P02AtanShifted.hi) = N3.frac (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (942117661583950730628619850138336487508549425736898324888293533529187952456276693366177370353101721854668228962747084768671281400744051401028391939988593193989 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P02AtanShifted.lo) = N3.frac (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P02AtanPositive.lo = N3.frac (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9889372a1c5ea493
  have hBridge46 : q11EdgeS001G019082P02AtanPositive.hi = N3.frac (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d85965de1184a94
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P02AtanShifted.hi) = q11EdgeS001G019082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P02AtanShifted.lo) = q11EdgeS001G019082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P02AtanValue_exact : atanI q11EdgeS001G019082P02AtanArgument = q11EdgeS001G019082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P02AtanArgument q11EdgeS001G019082P02AtanMagnitude q11EdgeS001G019082P02AtanPositive q11EdgeS001G019082P02AtanValue
    q11EdgeS001G019082P02AtanMagnitude_exact q11EdgeS001G019082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P02AtanArgument = N3.frac (595326245768067472469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (595326245768067472469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595326245768067472469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P02AtanPositive.lo = N3.frac (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9889372a1c5ea493
  have hBridge10 : q11EdgeS001G019082P02AtanPositive.hi = N3.frac (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d85965de1184a94
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1666810793205 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3298496347547373156321742655897292300622296456016520053072283751921329965908795078114244032883845790199887328224159646581184446272912215763872216362940408901416527748661248 rfl
  have hInt13 : (496727708961117561279569426263632392554755610249446160311505013285416459722953902097880716651484274541995066256683677685832839541593461356494907775304170932053666500368218673 : Int) * 1099511627776 < ((1666810793205 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324367903502856428031998545996545382836263572352894265374205182194501663054199127865701092208939160340603869752944603461441462933970215628874313395333597191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P02AtanPositive.lo) = N3.frac (1666810793205) 1099511627776 := root129_rdn_cert (1666810793205 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1666810793207 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3300777049861605607012102922942214479452934976378886295841842370155608140836596654074818020598270199246601430909581341276515094153947904002709394347319487319828135344603135 rfl
  have hInt17 : (496727708961415574208469049442253770664392733881461475570090622140471900217210390253828157956263274807829484053388197901826104792613807449875815328971443575768854193563420111 : Int) * 1099511627776 ≤ (1666810793207 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 324365622800542195581308185729500460657432933832531899131435623576267384879271326289740518221224735931557155650259181766746132286089179940635476217349218112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G019082P02AtanPositive.hi) = N3.frac (1666810793207) 1099511627776 := root129_rup_cert (1666810793207 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P02AtanValue.lo = N3.frac (1666810793205) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082P02AtanValue.hi = N3.frac (1666810793207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666810793205 : Int) * 1099511627776 = (1666810793205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P02AtanPositive.lo) = q11EdgeS001G019082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666810793207 : Int) * 1099511627776 = (1666810793207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P02AtanPositive.hi) = q11EdgeS001G019082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P02 : EV := ⟨⟨((-570335831153 : Rat) / 1099511627776), ((-285167915575 : Rat) / 549755813888)⟩, ⟨((354002196833 : Rat) / 549755813888), ((708004393667 : Rat) / 1099511627776)⟩, ⟨((1666810793205 : Rat) / 1099511627776), ((1666810793207 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082P02AtU_exact : edge q11EdgeS001G019082P02U q11EdgeS001G019082Y = q11EdgeS001G019082P02 := by
  refine q11Edge082_exact q11EdgeS001G019082P02U q11EdgeS001G019082Y q11EdgeS001G019082P02LogArgument q11EdgeS001G019082P02AtanArgument q11EdgeS001G019082P02LogValue q11EdgeS001G019082P02AtanValue q11EdgeS001G019082P02
    q11EdgeS001G019082P02LogArgument_exact q11EdgeS001G019082P02AtanArgument_exact q11EdgeS001G019082P02LogValue_exact q11EdgeS001G019082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P02U = N3.frac (595326245768067472469) (313151729055571405000) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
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
  have hInt17 : 0 < (313151729055571405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313151729055571404999 rfl
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (595326245768067472469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595326245768067472469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P02LogValue.lo = N3.frac (354002196833) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G019082P02LogValue.hi = N3.frac (708004393667) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354002196833 : Int) * (549755813888 : Int) = (354002196833 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.lo) = N3.frac (354002196833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708004393667 : Int) * (1099511627776 : Int) = (708004393667 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.hi) = N3.frac (708004393667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P02AtanValue.lo = N3.frac (1666810793205) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082P02AtanValue.hi = N3.frac (1666810793207) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354002196833 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195753617055 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195753617055) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34431396735476023067334934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595326245768067472469 : Int) * (-195753617055 : Int) * (34431396735476023067334934528000 : Int) = (-23307453187374618870619676271759 : Int) * 313151729055571405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.lo) - (1 : Rat))) = N3.frac (-23307453187374618870619676271759) (34431396735476023067334934528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1666810793205 : Int) * (2151962295967251441708433408 : Int) = (340455501288187536406640625 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.lo) = N3.frac (340455501288187536406640625) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34431396735476023067334934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34431396735476023067334934528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-23307453187374618870619676271759 : Int) * 2151962295967251441708433408 + (340455501288187536406640625 : Int) * 34431396735476023067334934528000) * (34431396735476023067334934528000 : Int) = (-17860165166763618288113426271759 : Int) * 34431396735476023067334934528000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.lo)) = N3.frac (-17860165166763618288113426271759) (34431396735476023067334934528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708004393667 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391507234109 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.hi) - (1 : Rat)) = N3.frac (-391507234109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595326245768067472469 : Int) * (-391507234109 : Int) * (344313967354760230673349345280000 : Int) = (-233074531873150862460428695245121 : Int) * 313151729055571405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.hi) - (1 : Rat))) = N3.frac (-233074531873150862460428695245121) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1666810793207 : Int) * (2151962295967251441708433408 : Int) = (340455501288596047681796875 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.hi) = N3.frac (340455501288596047681796875) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-233074531873150862460428695245121 : Int) * 2151962295967251441708433408 + (340455501288596047681796875 : Int) * 344313967354760230673349345280000) * (344313967354760230673349345280000 : Int) = (-178601651666975494831341195245121 : Int) * 344313967354760230673349345280000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.hi)) = N3.frac (-178601651666975494831341195245121) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34431396735476023067334934528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-570335831153 : Int) * 34431396735476023067334934528000 ≤ (-17860165166763618288113426271759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29928059432354496477416722006016 rfl
  have hInt80 : (-17860165166763618288113426271759 : Int) * 1099511627776 < ((-570335831153 : Int)+1) * 34431396735476023067334934528000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4503337303121526589918212521983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.lo))) = N3.frac (-570335831153) 1099511627776 := root129_rdn_cert (-570335831153 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344313967354760230673349345280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-570335831150 : Int)-1) * 344313967354760230673349345280000 < (-178601651666975494831341195245121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337086852694151060042056785199103 rfl
  have hInt84 : (-178601651666975494831341195245121 : Int) * 1099511627776 ≤ (-570335831150 : Int) * 344313967354760230673349345280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7227114660609170631292560080896 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.hi))) = N3.frac (-570335831150) 1099511627776 := root129_rup_cert (-570335831150 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P02.g.lo = N3.frac (-570335831153) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-570335831153 : Int) * 1099511627776 = (-570335831153 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.lo))) = q11EdgeS001G019082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P02.g.hi = N3.frac (-285167915575) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-570335831150 : Int) * 549755813888 = (-285167915575 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P02AtanValue.hi))) = q11EdgeS001G019082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P02.l.lo = N3.frac (354002196833) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354002196833 : Int) * 549755813888 = (354002196833 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.lo) = q11EdgeS001G019082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P02.l.hi = N3.frac (708004393667) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708004393667 : Int) * 1099511627776 = (708004393667 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P02LogValue.hi) = q11EdgeS001G019082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P02.a.lo = N3.frac (1666810793205) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1666810793205 : Int) * 1099511627776 = (1666810793205 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082P02AtanValue.lo = q11EdgeS001G019082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P02.a.hi = N3.frac (1666810793207) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1666810793207 : Int) * 1099511627776 = (1666810793207 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082P02AtanValue.hi = q11EdgeS001G019082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P02_exact : edge (q11EdgeS001G019082X - pinnedEdge 2) q11EdgeS001G019082Y = q11EdgeS001G019082P02 := by
  rw [q11EdgeS001G019082P02U_exact]
  exact q11EdgeS001G019082P02AtU_exact

end Li2Lean.P0.Q11Data
end
