/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P04U : Rat := ((122196650042648326979 : Rat) / 86133886866642605000)
def q11EdgeS004G010082P04LogArgument : Rat := ((18213224689251753252984782994107699266441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082P04AtanArgument : Rat := ((122196650042648326979 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082P04U_exact : q11EdgeS004G010082X - pinnedEdge 4 = q11EdgeS004G010082P04U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (24 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (122196650042648326979 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 4) = N3.frac (122196650042648326979) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P04U = N3.frac (122196650042648326979) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122196650042648326979 : Int) * 86133886866642605000 = (122196650042648326979 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 4) = q11EdgeS004G010082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P04LogArgument_exact : q11EdgeS004G010082P04U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P04LogArgument := by
  have hBridge1 : q11EdgeS004G010082P04U = N3.frac (122196650042648326979) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122196650042648326979 : Int) * (122196650042648326979 : Int) * (7419046466755587434695464801186025000000 : Int) = (14932021281645465371695720494107699266441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082P04U * q11EdgeS004G010082P04U) = N3.frac (14932021281645465371695720494107699266441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04U ^ 2) = (q11EdgeS004G010082P04U * q11EdgeS004G010082P04U) := pow_two q11EdgeS004G010082P04U
  have hBridge8 : (q11EdgeS004G010082P04U ^ 2) = N3.frac (14932021281645465371695720494107699266441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14932021281645465371695720494107699266441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (18213224689251753252984782994107699266441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P04U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (18213224689251753252984782994107699266441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P04LogArgument = N3.frac (18213224689251753252984782994107699266441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18213224689251753252984782994107699266441 : Int) * 7419046466755587434695464801186025000000 = (18213224689251753252984782994107699266441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082P04U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P04AtanArgument_exact : q11EdgeS004G010082P04U / q11EdgeS004G010082Y = q11EdgeS004G010082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P04U = N3.frac (122196650042648326979) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (122196650042648326979 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (122196650042648326979 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P04U / q11EdgeS004G010082Y) = N3.frac (122196650042648326979) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P04AtanArgument = N3.frac (122196650042648326979) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122196650042648326979 : Int) * 57281789493750000000 = (122196650042648326979 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082P04U / q11EdgeS004G010082Y) = q11EdgeS004G010082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P04LogK : Int := 1
def q11EdgeS004G010082P04LogDown : Rat := ((1349610924723 : Rat) / 1099511627776)
def q11EdgeS004G010082P04LogUp : Rat := ((337402731181 : Rat) / 274877906944)
def q11EdgeS004G010082P04LogY : Rat := ((250099296947 : Rat) / 2449122552499)
theorem q11EdgeS004G010082P04LogK_exact : logRed q11EdgeS004G010082P04LogArgument = q11EdgeS004G010082P04LogK := by
  have hBridge1 : q11EdgeS004G010082P04LogArgument = N3.frac (18213224689251753252984782994107699266441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-239100098917145515416846617563486416839 : Int) * 18213224689251753252984782994107699266441 + (586973520696208196217826794713252967354 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P04LogArgument.num = (18213224689251753252984782994107699266441 : Int) ∧ q11EdgeS004G010082P04LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-239100098917145515416846617563486416839) (586973520696208196217826794713252967354) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18213224689251753252984782994107699266441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18213224689251753252984782994107699266441 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18213224689251753252984782994107699266441 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14838092933511174869390929602372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18213224689251753252984782994107699266441 : Int) * 1 * (14838092933511174869390929602372050000000 : Int) = (18213224689251753252984782994107699266441 : Int) * 7419046466755587434695464801186025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P04LogArgument / pow2z (1 : Int)) = N3.frac (18213224689251753252984782994107699266441) (14838092933511174869390929602372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14838092933511174869390929602372050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14838092933511174869390929602372049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (18213224689251753252984782994107699266441 : Int) * 3 ≤ (4 : Int) * 14838092933511174869390929602372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4712697666289439718609369427165102200677 rfl
  have hBridge42 : (q11EdgeS004G010082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14838092933511174869390929602372050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14838092933511174869390929602372049999999 rfl
  have hInt45 : (2 : Int) * 14838092933511174869390929602372050000000 ≤ (18213224689251753252984782994107699266441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24963488200732910020172489777578997799323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18213224689251753252984782994107699266441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G010082P04LogDown_exact : rdn (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK) = q11EdgeS004G010082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogArgument = N3.frac (18213224689251753252984782994107699266441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14838092933511174869390929602372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18213224689251753252984782994107699266441 : Int) * 1 * (14838092933511174869390929602372050000000 : Int) = (18213224689251753252984782994107699266441 : Int) * 7419046466755587434695464801186025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK) = N3.frac (18213224689251753252984782994107699266441) (14838092933511174869390929602372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14838092933511174869390929602372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1349610924723 : Int) * 14838092933511174869390929602372050000000 ≤ (18213224689251753252984782994107699266441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7398519918350631963542342309632890265216 rfl
  have hInt18 : (18213224689251753252984782994107699266441 : Int) * 1099511627776 < ((1349610924723 : Int)+1) * 14838092933511174869390929602372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7439573015160542905848587292739159734783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK)) = N3.frac (1349610924723) 1099511627776 := root129_rdn_cert (1349610924723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P04LogDown = N3.frac (1349610924723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1349610924723 : Int) * 1099511627776 = (1349610924723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK)) = q11EdgeS004G010082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P04LogUp_exact : rup (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK) = q11EdgeS004G010082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogArgument = N3.frac (18213224689251753252984782994107699266441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14838092933511174869390929602372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18213224689251753252984782994107699266441 : Int) * 1 * (14838092933511174869390929602372050000000 : Int) = (18213224689251753252984782994107699266441 : Int) * 7419046466755587434695464801186025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK) = N3.frac (18213224689251753252984782994107699266441) (14838092933511174869390929602372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14838092933511174869390929602372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1349610924724 : Int)-1) * 14838092933511174869390929602372050000000 < (18213224689251753252984782994107699266441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7398519918350631963542342309632890265215 rfl
  have hInt18 : (18213224689251753252984782994107699266441 : Int) * 1099511627776 ≤ (1349610924724 : Int) * 14838092933511174869390929602372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7439573015160542905848587292739159734784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK)) = N3.frac (1349610924724) 1099511627776 := root129_rup_cert (1349610924724 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P04LogUp = N3.frac (337402731181) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1349610924724 : Int) * 274877906944 = (337402731181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P04LogArgument / pow2z q11EdgeS004G010082P04LogK)) = q11EdgeS004G010082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P04LogY_exact : logCoordinate q11EdgeS004G010082P04LogDown = q11EdgeS004G010082P04LogY := by
  have hBridge1 : q11EdgeS004G010082P04LogDown = N3.frac (1349610924723) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1349610924723 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (250099296947 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P04LogDown - (1 : Rat)) = N3.frac (250099296947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1349610924723 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2449122552499 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P04LogDown + (1 : Rat)) = N3.frac (2449122552499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250099296947 : Int) * 1099511627776 * (2449122552499 : Int) = (250099296947 : Int) * 1099511627776 * (2449122552499 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P04LogDown - (1 : Rat)) / (q11EdgeS004G010082P04LogDown + (1 : Rat))) = N3.frac (250099296947) (2449122552499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P04LogDown = ((q11EdgeS004G010082P04LogDown - (1 : Rat)) / (q11EdgeS004G010082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P04LogDown = N3.frac (250099296947) (2449122552499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt23 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250099296947 : Int) * 2449122552499 = (250099296947 : Int) * 2449122552499 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P04LogDown = q11EdgeS004G010082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P04LogH0 : Rat := ((3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924 : Rat) / 3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495)
def q11EdgeS004G010082P04LogH1 : Rat := ((214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181 : Rat) / 640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495)
def q11EdgeS004G010082P04LogH2 : Rat := ((21525213658247288338650472893612864802761640433318993719483767412773398667424 : Rat) / 106823869101499416354605018568336966236869033070413091751168359385008675325495)
def q11EdgeS004G010082P04LogH3 : Rat := ((512999885921921778237200681982257052568887219601385 : Rat) / 3561863437570131746728383165219679635891859681710099)
def q11EdgeS004G010082P04LogH4 : Rat := ((66543160973751840274282292 : Rat) / 593821926438762484103355099)
def q11EdgeS004G010082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P04LogP1 : Rat := ((62549658333383683520809 : Rat) / 5998201277159217011145001)
def q11EdgeS004G010082P04LogP2 : Rat := ((3912459757623034885158358104546934390336014481 : Rat) / 35978418561314462088165486517370501372645047290001)
def q11EdgeS004G010082P04LogP3 : Rat := ((244723021082433970612023524840409629695151570350161966113622888835129 : Rat) / 215805796164645285564858623370377709569432390041238569194279513909108435001)
def q11EdgeS004G010082P04LogP4 : Rat := ((15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361 : Rat) / 1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001)
def q11EdgeS004G010082P04LogP5 : Rat := ((957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049 : Rat) / 7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001)
def q11EdgeS004G010082P04LogP6 : Rat := ((59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641 : Rat) / 46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001)
theorem q11EdgeS004G010082P04LogH6_exact : hsum (q11EdgeS004G010082P04LogY ^ 2) 6 0 = q11EdgeS004G010082P04LogH6 := by
  have hBridge1 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt2 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge6 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge8 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P04LogH5_exact : hsum (q11EdgeS004G010082P04LogY ^ 2) 5 1 = q11EdgeS004G010082P04LogH5 := by
  have hBridge1 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt2 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge6 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge8 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62549658333383683520809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5998201277159217011145001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH6)) = q11EdgeS004G010082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 5 0 q11EdgeS004G010082P04LogH6 q11EdgeS004G010082P04LogH5 q11EdgeS004G010082P04LogH6_exact hBridge32
theorem q11EdgeS004G010082P04LogH4_exact : hsum (q11EdgeS004G010082P04LogY ^ 2) 4 2 = q11EdgeS004G010082P04LogH4 := by
  have hBridge1 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt2 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge6 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge8 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogH4 = N3.frac (66543160973751840274282292) (593821926438762484103355099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65980214048751387122595011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62549658333383683520809 : Int) * (1 : Int) * (65980214048751387122595011 : Int) = (62549658333383683520809 : Int) * 5998201277159217011145001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH5) = N3.frac (62549658333383683520809) (65980214048751387122595011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65980214048751387122595011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (593821926438762484103355099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65980214048751387122595011 + (62549658333383683520809 : Int) * 9) * (593821926438762484103355099 : Int) = (66543160973751840274282292 : Int) * 9 * 65980214048751387122595011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH5)) = N3.frac (66543160973751840274282292) (593821926438762484103355099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (593821926438762484103355099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (593821926438762484103355099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66543160973751840274282292 : Int) * 593821926438762484103355099 = (66543160973751840274282292 : Int) * 593821926438762484103355099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH5)) = q11EdgeS004G010082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 4 1 q11EdgeS004G010082P04LogH5 q11EdgeS004G010082P04LogH4 q11EdgeS004G010082P04LogH5_exact hBridge32
theorem q11EdgeS004G010082P04LogH3_exact : hsum (q11EdgeS004G010082P04LogY ^ 2) 3 3 = q11EdgeS004G010082P04LogH3 := by
  have hBridge1 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt2 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge6 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge8 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogH3 = N3.frac (512999885921921778237200681982257052568887219601385) (3561863437570131746728383165219679635891859681710099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P04LogH4 = N3.frac (66543160973751840274282292) (593821926438762484103355099) := rfl
  have hInt19 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (593821926438762484103355099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3561863437570131746728383165219679635891859681710099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62549658333383683520809 : Int) * (66543160973751840274282292 : Int) * (3561863437570131746728383165219679635891859681710099 : Int) = (4162251983331528704574515522302818870050122214228 : Int) * 5998201277159217011145001 * 593821926438762484103355099 := rfl
  have hBridge23 : ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH4) = N3.frac (4162251983331528704574515522302818870050122214228) (3561863437570131746728383165219679635891859681710099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3561863437570131746728383165219679635891859681710099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3561863437570131746728383165219679635891859681710099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3561863437570131746728383165219679635891859681710099 + (4162251983331528704574515522302818870050122214228 : Int) * 7) * (3561863437570131746728383165219679635891859681710099 : Int) = (512999885921921778237200681982257052568887219601385 : Int) * 7 * 3561863437570131746728383165219679635891859681710099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH4)) = N3.frac (512999885921921778237200681982257052568887219601385) (3561863437570131746728383165219679635891859681710099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3561863437570131746728383165219679635891859681710099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3561863437570131746728383165219679635891859681710099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (512999885921921778237200681982257052568887219601385 : Int) * 3561863437570131746728383165219679635891859681710099 = (512999885921921778237200681982257052568887219601385 : Int) * 3561863437570131746728383165219679635891859681710099 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH4)) = q11EdgeS004G010082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 3 2 q11EdgeS004G010082P04LogH4 q11EdgeS004G010082P04LogH3 q11EdgeS004G010082P04LogH4_exact hBridge32
theorem q11EdgeS004G010082P04LogH2_exact : hsum (q11EdgeS004G010082P04LogY ^ 2) 2 4 = q11EdgeS004G010082P04LogH2 := by
  have hBridge1 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt2 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge6 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge8 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogH2 = N3.frac (21525213658247288338650472893612864802761640433318993719483767412773398667424) (106823869101499416354605018568336966236869033070413091751168359385008675325495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P04LogH3 = N3.frac (512999885921921778237200681982257052568887219601385) (3561863437570131746728383165219679635891859681710099) := rfl
  have hInt19 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3561863437570131746728383165219679635891859681710099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21364773820299883270921003713667393247373806614082618350233671877001735065099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62549658333383683520809 : Int) * (512999885921921778237200681982257052568887219601385 : Int) * (21364773820299883270921003713667393247373806614082618350233671877001735065099 : Int) = (32087967589481013545893835989094311077566763847275073850019107154332720465 : Int) * 5998201277159217011145001 * 3561863437570131746728383165219679635891859681710099 := rfl
  have hBridge23 : ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH3) = N3.frac (32087967589481013545893835989094311077566763847275073850019107154332720465) (21364773820299883270921003713667393247373806614082618350233671877001735065099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21364773820299883270921003713667393247373806614082618350233671877001735065099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106823869101499416354605018568336966236869033070413091751168359385008675325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21364773820299883270921003713667393247373806614082618350233671877001735065099 + (32087967589481013545893835989094311077566763847275073850019107154332720465 : Int) * 5) * (106823869101499416354605018568336966236869033070413091751168359385008675325495 : Int) = (21525213658247288338650472893612864802761640433318993719483767412773398667424 : Int) * 5 * 21364773820299883270921003713667393247373806614082618350233671877001735065099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH3)) = N3.frac (21525213658247288338650472893612864802761640433318993719483767412773398667424) (106823869101499416354605018568336966236869033070413091751168359385008675325495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106823869101499416354605018568336966236869033070413091751168359385008675325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106823869101499416354605018568336966236869033070413091751168359385008675325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21525213658247288338650472893612864802761640433318993719483767412773398667424 : Int) * 106823869101499416354605018568336966236869033070413091751168359385008675325495 = (21525213658247288338650472893612864802761640433318993719483767412773398667424 : Int) * 106823869101499416354605018568336966236869033070413091751168359385008675325495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH3)) = q11EdgeS004G010082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 2 3 q11EdgeS004G010082P04LogH3 q11EdgeS004G010082P04LogH2 q11EdgeS004G010082P04LogH3_exact hBridge32
theorem q11EdgeS004G010082P04LogH1_exact : hsum (q11EdgeS004G010082P04LogY ^ 2) 1 5 = q11EdgeS004G010082P04LogH1 := by
  have hBridge1 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt2 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge6 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge8 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogH1 = N3.frac (214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181) (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P04LogH2 = N3.frac (21525213658247288338650472893612864802761640433318993719483767412773398667424) (106823869101499416354605018568336966236869033070413091751168359385008675325495) := rfl
  have hInt19 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106823869101499416354605018568336966236869033070413091751168359385008675325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62549658333383683520809 : Int) * (21525213658247288338650472893612864802761640433318993719483767412773398667424 : Int) * (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) = (1346394759876451782968884572274112973141516245998441625900946820712319956981425255644206229174426016 : Int) * 5998201277159217011145001 * 106823869101499416354605018568336966236869033070413091751168359385008675325495 := rfl
  have hBridge23 : ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH2) = N3.frac (1346394759876451782968884572274112973141516245998441625900946820712319956981425255644206229174426016) (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 + (1346394759876451782968884572274112973141516245998441625900946820712319956981425255644206229174426016 : Int) * 3) * (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) = (214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181 : Int) * 3 * 640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH2)) = N3.frac (214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181) (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181 : Int) * 640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 = (214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181 : Int) * 640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH2)) = q11EdgeS004G010082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 1 4 q11EdgeS004G010082P04LogH2 q11EdgeS004G010082P04LogH1 q11EdgeS004G010082P04LogH2_exact hBridge32
theorem q11EdgeS004G010082P04LogH0_exact : hsum (q11EdgeS004G010082P04LogY ^ 2) 0 6 = q11EdgeS004G010082P04LogH0 := by
  have hBridge1 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt2 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge6 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge8 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P04LogH0 = N3.frac (3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924) (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P04LogH1 = N3.frac (214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181) (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495) := rfl
  have hInt19 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62549658333383683520809 : Int) * (214930084118444058099712907152613695193534153561723998874107543878474560506824272732542675871280126181 : Int) * (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) = (13443803327174090469113382738972742124500581357710717900712255481284317767317194148895149906523617809023816966772035859200429 : Int) * 5998201277159217011145001 * 640751068075702818950232067741018746661177911947176671744619791173286721649528542430695408926317100495 := rfl
  have hBridge23 : ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH1) = N3.frac (13443803327174090469113382738972742124500581357710717900712255481284317767317194148895149906523617809023816966772035859200429) (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 + (13443803327174090469113382738972742124500581357710717900712255481284317767317194148895149906523617809023816966772035859200429 : Int) * 1) * (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) = (3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924 : Int) * 1 * 3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH1)) = N3.frac (3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924) (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924 : Int) * 3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 = (3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924 : Int) * 3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P04LogY ^ 2) * q11EdgeS004G010082P04LogH1)) = q11EdgeS004G010082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 0 5 q11EdgeS004G010082P04LogH1 q11EdgeS004G010082P04LogH0 q11EdgeS004G010082P04LogH1_exact hBridge32
theorem q11EdgeS004G010082P04LogP0_exact : (q11EdgeS004G010082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P04LogP0 := by
  have hBridge1 : q11EdgeS004G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P04LogP1_exact : (q11EdgeS004G010082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P04LogP1 := by
  have hBridge1 : q11EdgeS004G010082P04LogP1 = N3.frac (62549658333383683520809) (5998201277159217011145001) := rfl
  have hBridge2 : q11EdgeS004G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt4 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge8 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge10 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (62549658333383683520809 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 1 * 5998201277159217011145001 := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogP0 * (q11EdgeS004G010082P04LogY ^ 2)) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62549658333383683520809 : Int) * 5998201277159217011145001 = (62549658333383683520809 : Int) * 5998201277159217011145001 := rfl
  have hBridge19 : (q11EdgeS004G010082P04LogP0 * (q11EdgeS004G010082P04LogY ^ 2)) = q11EdgeS004G010082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 0 q11EdgeS004G010082P04LogP0 q11EdgeS004G010082P04LogP1 q11EdgeS004G010082P04LogP0_exact hBridge19
theorem q11EdgeS004G010082P04LogP2_exact : (q11EdgeS004G010082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P04LogP2 := by
  have hBridge1 : q11EdgeS004G010082P04LogP2 = N3.frac (3912459757623034885158358104546934390336014481) (35978418561314462088165486517370501372645047290001) := rfl
  have hBridge2 : q11EdgeS004G010082P04LogP1 = N3.frac (62549658333383683520809) (5998201277159217011145001) := rfl
  have hBridge3 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt4 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge8 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge10 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge9.trans hBridge8
  have hInt11 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35978418561314462088165486517370501372645047290001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62549658333383683520809 : Int) * (62549658333383683520809 : Int) * (35978418561314462088165486517370501372645047290001 : Int) = (3912459757623034885158358104546934390336014481 : Int) * 5998201277159217011145001 * 5998201277159217011145001 := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogP1 * (q11EdgeS004G010082P04LogY ^ 2)) = N3.frac (3912459757623034885158358104546934390336014481) (35978418561314462088165486517370501372645047290001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35978418561314462088165486517370501372645047290001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35978418561314462088165486517370501372645047290001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3912459757623034885158358104546934390336014481 : Int) * 35978418561314462088165486517370501372645047290001 = (3912459757623034885158358104546934390336014481 : Int) * 35978418561314462088165486517370501372645047290001 := rfl
  have hBridge19 : (q11EdgeS004G010082P04LogP1 * (q11EdgeS004G010082P04LogY ^ 2)) = q11EdgeS004G010082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 1 q11EdgeS004G010082P04LogP1 q11EdgeS004G010082P04LogP2 q11EdgeS004G010082P04LogP1_exact hBridge19
theorem q11EdgeS004G010082P04LogP3_exact : (q11EdgeS004G010082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P04LogP3 := by
  have hBridge1 : q11EdgeS004G010082P04LogP3 = N3.frac (244723021082433970612023524840409629695151570350161966113622888835129) (215805796164645285564858623370377709569432390041238569194279513909108435001) := rfl
  have hBridge2 : q11EdgeS004G010082P04LogP2 = N3.frac (3912459757623034885158358104546934390336014481) (35978418561314462088165486517370501372645047290001) := rfl
  have hBridge3 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt4 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge8 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge10 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge9.trans hBridge8
  have hInt11 : (35978418561314462088165486517370501372645047290001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215805796164645285564858623370377709569432390041238569194279513909108435001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3912459757623034885158358104546934390336014481 : Int) * (62549658333383683520809 : Int) * (215805796164645285564858623370377709569432390041238569194279513909108435001 : Int) = (244723021082433970612023524840409629695151570350161966113622888835129 : Int) * 35978418561314462088165486517370501372645047290001 * 5998201277159217011145001 := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogP2 * (q11EdgeS004G010082P04LogY ^ 2)) = N3.frac (244723021082433970612023524840409629695151570350161966113622888835129) (215805796164645285564858623370377709569432390041238569194279513909108435001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215805796164645285564858623370377709569432390041238569194279513909108435001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (215805796164645285564858623370377709569432390041238569194279513909108435001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244723021082433970612023524840409629695151570350161966113622888835129 : Int) * 215805796164645285564858623370377709569432390041238569194279513909108435001 = (244723021082433970612023524840409629695151570350161966113622888835129 : Int) * 215805796164645285564858623370377709569432390041238569194279513909108435001 := rfl
  have hBridge19 : (q11EdgeS004G010082P04LogP2 * (q11EdgeS004G010082P04LogY ^ 2)) = q11EdgeS004G010082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 2 q11EdgeS004G010082P04LogP2 q11EdgeS004G010082P04LogP3 q11EdgeS004G010082P04LogP2_exact hBridge19
theorem q11EdgeS004G010082P04LogP4_exact : (q11EdgeS004G010082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P04LogP4 := by
  have hBridge1 : q11EdgeS004G010082P04LogP4 = N3.frac (15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361) (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001) := rfl
  have hBridge2 : q11EdgeS004G010082P04LogP3 = N3.frac (244723021082433970612023524840409629695151570350161966113622888835129) (215805796164645285564858623370377709569432390041238569194279513909108435001) := rfl
  have hBridge3 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt4 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge8 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge10 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge9.trans hBridge8
  have hInt11 : (215805796164645285564858623370377709569432390041238569194279513909108435001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244723021082433970612023524840409629695151570350161966113622888835129 : Int) * (62549658333383683520809 : Int) * (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 : Int) = (15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361 : Int) * 215805796164645285564858623370377709569432390041238569194279513909108435001 * 5998201277159217011145001 := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogP3 * (q11EdgeS004G010082P04LogY ^ 2)) = N3.frac (15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361) (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361 : Int) * 1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 = (15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361 : Int) * 1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 := rfl
  have hBridge19 : (q11EdgeS004G010082P04LogP3 * (q11EdgeS004G010082P04LogY ^ 2)) = q11EdgeS004G010082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 3 q11EdgeS004G010082P04LogP3 q11EdgeS004G010082P04LogP4 q11EdgeS004G010082P04LogP3_exact hBridge19
theorem q11EdgeS004G010082P04LogP5_exact : (q11EdgeS004G010082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P04LogP5 := by
  have hBridge1 : q11EdgeS004G010082P04LogP5 = N3.frac (957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049) (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001) := rfl
  have hBridge2 : q11EdgeS004G010082P04LogP4 = N3.frac (15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361) (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001) := rfl
  have hBridge3 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt4 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge8 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge10 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge9.trans hBridge8
  have hInt11 : (1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15307341355019696880166557780593647511753484508610267823487490949587635898506708911441699361 : Int) * (62549658333383683520809 : Int) * (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 : Int) = (957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049 : Int) * 1294446602173137007980266803517209589214500832216518528777009679137952973029350590769081634194580001 * 5998201277159217011145001 := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogP4 * (q11EdgeS004G010082P04LogY ^ 2)) = N3.frac (957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049) (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049 : Int) * 7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 = (957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049 : Int) * 7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 := rfl
  have hBridge19 : (q11EdgeS004G010082P04LogP4 * (q11EdgeS004G010082P04LogY ^ 2)) = q11EdgeS004G010082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 4 q11EdgeS004G010082P04LogP4 q11EdgeS004G010082P04LogP5 q11EdgeS004G010082P04LogP4_exact hBridge19
theorem q11EdgeS004G010082P04LogP6_exact : (q11EdgeS004G010082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P04LogP6 := by
  have hBridge1 : q11EdgeS004G010082P04LogP6 = N3.frac (59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641) (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001) := rfl
  have hBridge2 : q11EdgeS004G010082P04LogP5 = N3.frac (957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049) (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001) := rfl
  have hBridge3 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hInt4 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge8 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge10 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge9.trans hBridge8
  have hInt11 : (7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957468971748956468964963399433361687622012361347229728160303738230260478565507414187198463740103672207966565503049 : Int) * (62549658333383683520809 : Int) * (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 : Int) = (59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641 : Int) * 7764351262369319295448004562323442916235745383350753747812639125796850151812206381540789005718742862500425303199445305725001 * 5998201277159217011145001 := rfl
  have hBridge15 : (q11EdgeS004G010082P04LogP5 * (q11EdgeS004G010082P04LogY ^ 2)) = N3.frac (59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641) (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641 : Int) * 46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 = (59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641 : Int) * 46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 := rfl
  have hBridge19 : (q11EdgeS004G010082P04LogP5 * (q11EdgeS004G010082P04LogY ^ 2)) = q11EdgeS004G010082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04LogY ^ 2) 5 q11EdgeS004G010082P04LogP5 q11EdgeS004G010082P04LogP6 q11EdgeS004G010082P04LogP5_exact hBridge19
def q11EdgeS004G010082P04LogPositive : QI := ⟨((987468557367 : Rat) / 1099511627776), ((987468557369 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082P04LogPositive_exact : logPos q11EdgeS004G010082P04LogArgument q11EdgeS004G010082P04LogK = q11EdgeS004G010082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P04LogArgument q11EdgeS004G010082P04LogK q11EdgeS004G010082P04LogDown q11EdgeS004G010082P04LogUp q11EdgeS004G010082P04LogY q11EdgeS004G010082P04LogH0 q11EdgeS004G010082P04LogP6 q11EdgeS004G010082P04LogPositive
    q11EdgeS004G010082P04LogDown_exact q11EdgeS004G010082P04LogUp_exact q11EdgeS004G010082P04LogY_exact q11EdgeS004G010082P04LogH0_exact q11EdgeS004G010082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P04LogDown = N3.frac (1349610924723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P04LogUp = N3.frac (337402731181) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G010082P04LogY = N3.frac (250099296947) (2449122552499) := rfl
  have hBridge7 : q11EdgeS004G010082P04LogH0 = N3.frac (3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924) (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495) := rfl
  have hBridge8 : q11EdgeS004G010082P04LogP6 = N3.frac (59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641) (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1349610924723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1349610924722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2449122552499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2449122552498 rfl
  have hInt15 : (0 : Int) * 2449122552499 ≤ (250099296947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250099296947 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G010082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250099296947 : Int) * (3856797678199987141715875641089076985661194546116333823067968622750725142914359353011585707737301334746734342050497462193075924 : Int) * (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 : Int) = (964582387784638732607580553064861059515022755923885858422455643145412227477317372819111372650732481987242961251010033666096001363792404028 : Int) * 2449122552499 * 3843353874872813051246762258350104243536693964758623105167256367269440825147042158862690557830777716937710525083725426333875495 := rfl
  have hBridge21 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0) = N3.frac (964582387784638732607580553064861059515022755923885858422455643145412227477317372819111372650732481987242961251010033666096001363792404028) (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (964582387784638732607580553064861059515022755923885858422455643145412227477317372819111372650732481987242961251010033666096001363792404028 : Int) * (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 : Int) = (1929164775569277465215161106129722119030045511847771716844911286290824454954634745638222745301464963974485922502020067332192002727584808056 : Int) * 1 * 9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) = N3.frac (1929164775569277465215161106129722119030045511847771716844911286290824454954634745638222745301464963974485922502020067332192002727584808056) (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (114060882453413998019991011281321518900420116972240117619305917772051912455504121278916147423762406663552751619092431622917913648645612862598689973936254855682499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250099296947 : Int) * (59889357047713421649194591354891133059527562060053298810058892524484560328500589351348759971826911750190775292186601874468082362544446641 : Int) * (114060882453413998019991011281321518900420116972240117619305917772051912455504121278916147423762406663552751619092431622917913648645612862598689973936254855682499 : Int) = (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027 : Int) * 2449122552499 * 46572141658256429845051319746550972246688609897354985966633563453749849056995228142211614643936695478286682558557150155300964996851015615967441870001 := rfl
  have hBridge31 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) = N3.frac (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027) (114060882453413998019991011281321518900420116972240117619305917772051912455504121278916147423762406663552751619092431622917913648645612862598689973936254855682499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2449122552499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250099296947 : Int) * (250099296947 : Int) * (5998201277159217011145001 : Int) = (62549658333383683520809 : Int) * 2449122552499 * 2449122552499 := rfl
  have hBridge36 : (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) = N3.frac (62549658333383683520809) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G010082P04LogY ^ 2) = (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogY) := pow_two q11EdgeS004G010082P04LogY
  have hBridge38 : (q11EdgeS004G010082P04LogY ^ 2) = N3.frac (62549658333383683520809) (5998201277159217011145001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5998201277159217011145001 - (62549658333383683520809 : Int) * 1) * (5998201277159217011145001 : Int) = (5935651618825833327624192 : Int) * 1 * 5998201277159217011145001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2)) = N3.frac (5935651618825833327624192) (5998201277159217011145001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (114060882453413998019991011281321518900420116972240117619305917772051912455504121278916147423762406663552751619092431622917913648645612862598689973936254855682499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5998201277159217011145001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (112871447671718207754561615094366092682698436803886847848199930013554219537073917035821255065226783486702783833879342789533129373807150940696692153264900363255808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5935651618825833327624192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027 : Int) * 5998201277159217011145001 * (112871447671718207754561615094366092682698436803886847848199930013554219537073917035821255065226783486702783833879342789533129373807150940696692153264900363255808 : Int) = (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027 : Int) * 114060882453413998019991011281321518900420116972240117619305917772051912455504121278916147423762406663552751619092431622917913648645612862598689973936254855682499 * (5935651618825833327624192 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))) = N3.frac (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027) (112871447671718207754561615094366092682698436803886847848199930013554219537073917035821255065226783486702783833879342789533129373807150940696692153264900363255808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112871447671718207754561615094366092682698436803886847848199930013554219537073917035821255065226783486702783833879342789533129373807150940696692153264900363255808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027 : Int) * (56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 : Int) = (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027 : Int) * 1 * 112871447671718207754561615094366092682698436803886847848199930013554219537073917035821255065226783486702783833879342789533129373807150940696692153264900363255808 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2)))) = N3.frac (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027) (56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G010082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G010082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G010082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((337402731181 : Int) * 1099511627776 - (1349610924723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G010082P04LogUp - q11EdgeS004G010082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1349610924723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1349610924723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1349610924723 : Int) = (1 : Int) * 1099511627776 * (1349610924723 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G010082P04LogUp - q11EdgeS004G010082P04LogDown) / q11EdgeS004G010082P04LogDown) = N3.frac (1) (1349610924723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1929164775569277465215161106129722119030045511847771716844911286290824454954634745638222745301464963974485922502020067332192002727584808056 : Int) * 56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 - (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027 : Int) * 9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005) * (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) = (1908475003845788120067957518163490196198963646855304569344987429252154391059797854511771327387414167602577068855199489214116732914318689950394473597305962612352337 : Int) * 9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 * 56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) = N3.frac (1908475003845788120067957518163490196198963646855304569344987429252154391059797854511771327387414167602577068855199489214116732914318689950394473597305962612352337) (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G010082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1908475003845788120067957518163490196198963646855304569344987429252154391059797854511771327387414167602577068855199489214116732914318689950394473597305962612352337 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160) * (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 : Int) = (797556722230328145026547487742322332925369962749130087547509712945765943565267063987988282914919005822884192597941558132382285595365838752000011709575682342668192410035810605697 : Int) * 9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) + ((q11EdgeS004G010082P04LogK : Rat) * L2.lo)) = N3.frac (797556722230328145026547487742322332925369962749130087547509712945765943565267063987988282914919005822884192597941558132382285595365838752000011709575682342668192410035810605697) (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1929164775569277465215161106129722119030045511847771716844911286290824454954634745638222745301464963974485922502020067332192002727584808056 : Int) * 56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 + (14978286092240986288399336566653236547912072371188241025743840712039022521714404763447479635154166155896926193700727631137459748463656870953255705027 : Int) * 9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005) * (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) = (1908475003850730954478397043638661977265959214916115553227479548790649858494770731943937080959351835882177943686645474858037973032594051667387480364720536995011247 : Int) * 9412844652185426159049910876479824981313319446137447371747948230523643112564560639113756153853300494608777306982231181826888144105267112005 * 56435723835859103877280807547183046341349218401943423924099965006777109768536958517910627532613391743351391916939671394766564686903575470348346076632450181627904 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) = N3.frac (1908475003850730954478397043638661977265959214916115553227479548790649858494770731943937080959351835882177943686645474858037973032594051667387480364720536995011247) (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1349610924723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1908475003850730954478397043638661977265959214916115553227479548790649858494770731943937080959351835882177943686645474858037973032594051667387480364720536995011247 : Int) * 1349610924723 + (1 : Int) * 9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160) * (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) = (1908475003857630642575415053286609456586909921074800484325141188467676604863658218428970115136819985830682463367670383290769388137286602342567385632331134369045167 : Int) * 9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 * 1349610924723 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) + ((q11EdgeS004G010082P04LogUp - q11EdgeS004G010082P04LogDown) / q11EdgeS004G010082P04LogDown)) = N3.frac (1908475003857630642575415053286609456586909921074800484325141188467676604863658218428970115136819985830682463367670383290769388137286602342567385632331134369045167) (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G010082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1908475003857630642575415053286609456586909921074800484325141188467676604863658218428970115136819985830682463367670383290769388137286602342567385632331134369045167 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160) * (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 : Int) = (797556722231457535983118058645722373792955870443448965494980986392024763026263392164803030807414582336514167731394174224521113385555863907287696646896797999454186663446565217663 : Int) * 9311894432916752139751333245285202646322621036320664947476494226118223111808598155455253542881209637652979666295045780136483173339089952607477102644354279968604160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) + ((q11EdgeS004G010082P04LogUp - q11EdgeS004G010082P04LogDown) / q11EdgeS004G010082P04LogDown)) + ((q11EdgeS004G010082P04LogK : Rat) * L2.hi)) = N3.frac (797556722231457535983118058645722373792955870443448965494980986392024763026263392164803030807414582336514167731394174224521113385555863907287696646896797999454186663446565217663) (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (987468557367 : Int) * 888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 ≤ (797556722230328145026547487742322332925369962749130087547509712945765943565267063987988282914919005822884192597941558132382285595365838752000011709575682342668192410035810605697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462212664363783272442884466444683001323393128386451627822476251893562461531661772864092528674127036907882073681472620705586197565530693059804702254191633546042557521552969039872 rfl
  have hInt114 : (797556722230328145026547487742322332925369962749130087547509712945765943565267063987988282914919005822884192597941558132382285595365838752000011709575682342668192410035810605697 : Int) * 1099511627776 < ((987468557367 : Int)+1) * 888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425838791412121587076247503511257497631629782334436981823032917314794692533336677935396830502624065315798390709763282093684734950480540518636641305488759669957442478447030960127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) + ((q11EdgeS004G010082P04LogK : Rat) * L2.lo))) = N3.frac (987468557367) 1099511627776 := root129_rdn_cert (987468557367 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((987468557369 : Int)-1) * 888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 < (797556722231457535983118058645722373792955870443448965494980986392024763026263392164803030807414582336514167731394174224521113385555863907287696646896797999454186663446565217663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815939697642280549538754283713047146867402737295572708072606925641385043915341120145479956878224944213090359723411258870694827898269098481939767303639122376283200868788876607487 rfl
  have hInt118 : (797556722231457535983118058645722373792955870443448965494980986392024763026263392164803030807414582336514167731394174224521113385555863907287696646896797999454186663446565217663 : Int) * 1099511627776 ≤ (987468557369 : Int) * 888051455775904859519131969955940498955022910720888609645509169208357154064998450799489359176751102223680464391235902799270932516011233578441343559680393216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72111758133624309980377686242893352087620173425315901572902243566972110149657330654009402298526158010590104667824643928576104617742135096501576256041270839716799131211123392512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) + ((q11EdgeS004G010082P04LogUp - q11EdgeS004G010082P04LogDown) / q11EdgeS004G010082P04LogDown)) + ((q11EdgeS004G010082P04LogK : Rat) * L2.hi))) = N3.frac (987468557369) 1099511627776 := root129_rup_cert (987468557369 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G010082P04LogPositive.lo = N3.frac (987468557367) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G010082P04LogPositive.hi = N3.frac (987468557369) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (987468557367 : Int) * 1099511627776 = (987468557367 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) + ((q11EdgeS004G010082P04LogK : Rat) * L2.lo))) = q11EdgeS004G010082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (987468557369 : Int) * 1099511627776 = (987468557369 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P04LogY * q11EdgeS004G010082P04LogP6) / ((1 : Rat) - (q11EdgeS004G010082P04LogY ^ 2))))) + ((q11EdgeS004G010082P04LogUp - q11EdgeS004G010082P04LogDown) / q11EdgeS004G010082P04LogDown)) + ((q11EdgeS004G010082P04LogK : Rat) * L2.hi))) = q11EdgeS004G010082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G010082P04LogValue : QI := ⟨((987468557367 : Rat) / 1099511627776), ((987468557369 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G010082P04LogValue_exact : logI q11EdgeS004G010082P04LogArgument = q11EdgeS004G010082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P04LogArgument q11EdgeS004G010082P04LogK q11EdgeS004G010082P04LogPositive q11EdgeS004G010082P04LogValue q11EdgeS004G010082P04LogK_exact q11EdgeS004G010082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P04LogArgument = N3.frac (18213224689251753252984782994107699266441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (18213224689251753252984782994107699266441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18213224689251753252984782994107699266440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P04LogPositive.lo = N3.frac (987468557367) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G010082P04LogPositive.hi = N3.frac (987468557369) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G010082P04LogValue.lo = N3.frac (987468557367) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G010082P04LogValue.hi = N3.frac (987468557369) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (987468557367 : Int) * 1099511627776 = (987468557367 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G010082P04LogPositive.lo = q11EdgeS004G010082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (987468557369 : Int) * 1099511627776 = (987468557369 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G010082P04LogPositive.hi = q11EdgeS004G010082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P04AtanMagnitude : Rat := ((122196650042648326979 : Rat) / 57281789493750000000)
def q11EdgeS004G010082P04AtanReduced : Rat := ((57281789493750000000 : Rat) / 122196650042648326979)
def q11EdgeS004G010082P04AtanRatio : Rat := ((-7633071055148326979 : Rat) / 301675089579046653958)
def q11EdgeS004G010082P04AtanDown : Rat := ((-27820163715 : Rat) / 1099511627776)
def q11EdgeS004G010082P04AtanUp : Rat := ((-13910081857 : Rat) / 549755813888)
def q11EdgeS004G010082P04AtanIndex : Nat := 2
theorem q11EdgeS004G010082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P04AtanArgument = q11EdgeS004G010082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P04AtanArgument = N3.frac (122196650042648326979) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (122196650042648326979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122196650042648326979 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P04AtanMagnitude = N3.frac (122196650042648326979) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122196650042648326979 : Int) * 57281789493750000000 = (122196650042648326979 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082P04AtanArgument = q11EdgeS004G010082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P04AtanMagnitude = q11EdgeS004G010082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P04AtanMagnitude = N3.frac (122196650042648326979) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (1 : Int) * 57281789493750000000 < (122196650042648326979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64914860548898326978 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57281789493750000000 * (122196650042648326979 : Int) = (57281789493750000000 : Int) * 1 * (122196650042648326979 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P04AtanMagnitude) = N3.frac (57281789493750000000) (122196650042648326979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P04AtanReduced = N3.frac (57281789493750000000) (122196650042648326979) := rfl
  have hInt14 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57281789493750000000 : Int) * 122196650042648326979 = (57281789493750000000 : Int) * 122196650042648326979 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P04AtanMagnitude) = q11EdgeS004G010082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P04AtanIndex_exact : atIdx q11EdgeS004G010082P04AtanReduced = q11EdgeS004G010082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P04AtanReduced = N3.frac (57281789493750000000) (122196650042648326979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (122196650042648326979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122196650042648326978 rfl
  have hInt12 : (1 : Int) * 122196650042648326979 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336057665907351673021 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (122196650042648326979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122196650042648326978 rfl
  have hInt24 : (3 : Int) * 122196650042648326979 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91664365822055019063 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (122196650042648326979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122196650042648326978 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (57281789493750000000 : Int) * 8 < (5 : Int) * 122196650042648326979 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152728934263241634894 rfl
  have hBridge37 : q11EdgeS004G010082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G010082P04AtanIndex]
theorem q11EdgeS004G010082P04AtanRatio_exact : (q11EdgeS004G010082P04AtanReduced - (q11EdgeS004G010082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P04AtanReduced * ((q11EdgeS004G010082P04AtanIndex : Rat) / 4)) = q11EdgeS004G010082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P04AtanReduced = N3.frac (57281789493750000000) (122196650042648326979) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G010082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G010082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244393300085296653958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57281789493750000000 : Int) * 2 - (1 : Int) * 122196650042648326979) * (244393300085296653958 : Int) = (-7633071055148326979 : Int) * 122196650042648326979 * 2 := rfl
  have hBridge16 : (q11EdgeS004G010082P04AtanReduced - ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7633071055148326979) (244393300085296653958) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57281789493750000000 : Int) * (1 : Int) * (122196650042648326979 : Int) = (28640894746875000000 : Int) * 122196650042648326979 * 2 := rfl
  have hBridge22 : (q11EdgeS004G010082P04AtanReduced * ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (28640894746875000000) (122196650042648326979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 122196650042648326979 + (28640894746875000000 : Int) * 1) * (122196650042648326979 : Int) = (150837544789523326979 : Int) * 1 * 122196650042648326979 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P04AtanReduced * ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (150837544789523326979) (122196650042648326979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (244393300085296653958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (122196650042648326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301675089579046653958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150837544789523326979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7633071055148326979 : Int) * 122196650042648326979 * (301675089579046653958 : Int) = (-7633071055148326979 : Int) * 244393300085296653958 * (150837544789523326979 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P04AtanReduced - ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P04AtanReduced * ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7633071055148326979) (301675089579046653958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P04AtanRatio = N3.frac (-7633071055148326979) (301675089579046653958) := rfl
  have hInt35 : (301675089579046653958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (301675089579046653958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7633071055148326979 : Int) * 301675089579046653958 = (-7633071055148326979 : Int) * 301675089579046653958 := rfl
  have hBridge38 : ((q11EdgeS004G010082P04AtanReduced - ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P04AtanReduced * ((q11EdgeS004G010082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P04AtanDown_exact : rdn q11EdgeS004G010082P04AtanRatio = q11EdgeS004G010082P04AtanDown := by
  have hBridge1 : q11EdgeS004G010082P04AtanRatio = N3.frac (-7633071055148326979) (301675089579046653958) := rfl
  have hInt2 : 0 < (301675089579046653958 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-27820163715 : Int) * 301675089579046653958 ≤ (-7633071055148326979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50361484931126165266 rfl
  have hInt4 : (-7633071055148326979 : Int) * 1099511627776 < ((-27820163715 : Int)+1) * 301675089579046653958 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251313604647920488691 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P04AtanRatio) = N3.frac (-27820163715) 1099511627776 := root129_rdn_cert (-27820163715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27820163715 : Int) * 1099511627776 = (-27820163715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P04AtanRatio) = q11EdgeS004G010082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P04AtanUp_exact : rup q11EdgeS004G010082P04AtanRatio = q11EdgeS004G010082P04AtanUp := by
  have hBridge1 : q11EdgeS004G010082P04AtanRatio = N3.frac (-7633071055148326979) (301675089579046653958) := rfl
  have hInt2 : 0 < (301675089579046653958 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-27820163714 : Int)-1) * 301675089579046653958 < (-7633071055148326979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50361484931126165265 rfl
  have hInt4 : (-7633071055148326979 : Int) * 1099511627776 ≤ (-27820163714 : Int) * 301675089579046653958 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251313604647920488692 rfl
  have hBridge5 : (rup q11EdgeS004G010082P04AtanRatio) = N3.frac (-27820163714) 1099511627776 := root129_rup_cert (-27820163714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P04AtanUp = N3.frac (-13910081857) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27820163714 : Int) * 549755813888 = (-13910081857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P04AtanRatio) = q11EdgeS004G010082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P04AtanH0 : Rat := ((198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G010082P04AtanH1 : Rat := ((164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G010082P04AtanH2 : Rat := ((135985041919233657335113454670836997258835314594776801771353428009306817877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G010082P04AtanH3 : Rat := ((16068517095089674091476805949882327655288814560311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G010082P04AtanH4 : Rat := ((13291218362178756298356911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P04AtanP1 : Rat := ((773961509129402601225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082P04AtanP2 : Rat := ((599016417613862346041997530253796371500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082P04AtanP3 : Rat := ((463615650569713363276659281086416956175215204346772331713265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082P04AtanP4 : Rat := ((358820668570945135491409964079141527105177226099990947448889885099383257714375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082P04AtanP5 : Rat := ((277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082P04AtanP6 : Rat := ((214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082P04AtanH6_exact : hsum (-q11EdgeS004G010082P04AtanDown ^ 2) 6 0 = q11EdgeS004G010082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge8 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (-773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P04AtanH5_exact : hsum (-q11EdgeS004G010082P04AtanDown ^ 2) 5 1 = q11EdgeS004G010082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge8 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (-773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-773961509129402601225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH6)) = q11EdgeS004G010082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P04AtanDown ^ 2) 5 0 q11EdgeS004G010082P04AtanH6 q11EdgeS004G010082P04AtanH5 q11EdgeS004G010082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8837565e404c7cf4 : q11EdgeS004G010082P04AtanH4 = N3.frac (13291218362178756298356911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanH4_exact : hsum (-q11EdgeS004G010082P04AtanDown ^ 2) 4 2 = q11EdgeS004G010082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge8 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (-773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P04AtanH4 = N3.frac (13291218362178756298356911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8837565e404c7cf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-773961509129402601225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-773961509129402601225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH5) = N3.frac (-773961509129402601225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-773961509129402601225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291218362178756298356911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH5)) = N3.frac (13291218362178756298356911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291218362178756298356911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291218362178756298356911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH5)) = q11EdgeS004G010082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P04AtanDown ^ 2) 4 1 q11EdgeS004G010082P04AtanH5 q11EdgeS004G010082P04AtanH4 q11EdgeS004G010082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_79093001080df975 : q11EdgeS004G010082P04AtanH3 = N3.frac (16068517095089674091476805949882327655288814560311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanH3_exact : hsum (-q11EdgeS004G010082P04AtanDown ^ 2) 3 3 = q11EdgeS004G010082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge8 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (-773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P04AtanH3 = N3.frac (16068517095089674091476805949882327655288814560311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79093001080df975
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P04AtanH4 = N3.frac (13291218362178756298356911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8837565e404c7cf4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-773961509129402601225 : Int) * (13291218362178756298356911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1142987935751144109103887142397937275206201775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH4) = N3.frac (-1142987935751144109103887142397937275206201775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1142987935751144109103887142397937275206201775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068517095089674091476805949882327655288814560311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH4)) = N3.frac (16068517095089674091476805949882327655288814560311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068517095089674091476805949882327655288814560311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068517095089674091476805949882327655288814560311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH4)) = q11EdgeS004G010082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P04AtanDown ^ 2) 3 2 q11EdgeS004G010082P04AtanH4 q11EdgeS004G010082P04AtanH3 q11EdgeS004G010082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78bd69959ce9c4ba : q11EdgeS004G010082P04AtanH2 = N3.frac (135985041919233657335113454670836997258835314594776801771353428009306817877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanH2_exact : hsum (-q11EdgeS004G010082P04AtanDown ^ 2) 2 4 = q11EdgeS004G010082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge8 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (-773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P04AtanH2 = N3.frac (135985041919233657335113454670836997258835314594776801771353428009306817877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78bd69959ce9c4ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P04AtanH3 = N3.frac (16068517095089674091476805949882327655288814560311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79093001080df975
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-773961509129402601225 : Int) * (16068517095089674091476805949882327655288814560311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12436413740387208560090577273545691976189092929171600802049898044980975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH3) = N3.frac (-12436413740387208560090577273545691976189092929171600802049898044980975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12436413740387208560090577273545691976189092929171600802049898044980975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135985041919233657335113454670836997258835314594776801771353428009306817877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH3)) = N3.frac (135985041919233657335113454670836997258835314594776801771353428009306817877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135985041919233657335113454670836997258835314594776801771353428009306817877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135985041919233657335113454670836997258835314594776801771353428009306817877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH3)) = q11EdgeS004G010082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P04AtanDown ^ 2) 2 3 q11EdgeS004G010082P04AtanH3 q11EdgeS004G010082P04AtanH2 q11EdgeS004G010082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6cd9977f5648f5a6 : q11EdgeS004G010082P04AtanH1 = N3.frac (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanH1_exact : hsum (-q11EdgeS004G010082P04AtanDown ^ 2) 1 5 = q11EdgeS004G010082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge8 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (-773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P04AtanH1 = N3.frac (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd9977f5648f5a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P04AtanH2 = N3.frac (135985041919233657335113454670836997258835314594776801771353428009306817877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78bd69959ce9c4ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-773961509129402601225 : Int) * (135985041919233657335113454670836997258835314594776801771353428009306817877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-21049437652567031141342565936195616651275895451904932267921179412381058416259234427082226419865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH2) = N3.frac (-21049437652567031141342565936195616651275895451904932267921179412381058416259234427082226419865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-21049437652567031141342565936195616651275895451904932267921179412381058416259234427082226419865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH2)) = N3.frac (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH2)) = q11EdgeS004G010082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P04AtanDown ^ 2) 1 4 q11EdgeS004G010082P04AtanH2 q11EdgeS004G010082P04AtanH1 q11EdgeS004G010082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11113ff5b25f8e41 : q11EdgeS004G010082P04AtanH0 = N3.frac (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanH0_exact : hsum (-q11EdgeS004G010082P04AtanDown ^ 2) 0 6 = q11EdgeS004G010082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge8 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (-773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P04AtanH0 = N3.frac (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11113ff5b25f8e41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P04AtanH1 = N3.frac (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd9977f5648f5a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-773961509129402601225 : Int) * (164407853452952375250992643677246925974454420535106548489118440264073775709860544648486834014856757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-42415116790390894917674385253954033382658446778933690553954207304510805904339045269289306660093504549417862550522575775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH1) = N3.frac (-42415116790390894917674385253954033382658446778933690553954207304510805904339045269289306660093504549417862550522575775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-42415116790390894917674385253954033382658446778933690553954207304510805904339045269289306660093504549417862550522575775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH1)) = N3.frac (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P04AtanDown ^ 2)) * q11EdgeS004G010082P04AtanH1)) = q11EdgeS004G010082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P04AtanDown ^ 2) 0 5 q11EdgeS004G010082P04AtanH1 q11EdgeS004G010082P04AtanH0 q11EdgeS004G010082P04AtanH1_exact hBridge33
theorem q11EdgeS004G010082P04AtanP0_exact : (q11EdgeS004G010082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ccfb879ccd8b0ca6 : q11EdgeS004G010082P04AtanP1 = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanP1_exact : (q11EdgeS004G010082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P04AtanP1 = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccfb879ccd8b0ca6
  have hBridge2 : q11EdgeS004G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge10 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (773961509129402601225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04AtanP0 * (q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (773961509129402601225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (773961509129402601225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P04AtanP0 * (q11EdgeS004G010082P04AtanDown ^ 2)) = q11EdgeS004G010082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04AtanDown ^ 2) 0 q11EdgeS004G010082P04AtanP0 q11EdgeS004G010082P04AtanP1 q11EdgeS004G010082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ff2c261e91640515 : q11EdgeS004G010082P04AtanP2 = N3.frac (599016417613862346041997530253796371500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanP2_exact : (q11EdgeS004G010082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P04AtanP2 = N3.frac (599016417613862346041997530253796371500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff2c261e91640515
  have hBridge2 : q11EdgeS004G010082P04AtanP1 = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ccfb879ccd8b0ca6
  have hBridge3 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge10 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (773961509129402601225 : Int) * (773961509129402601225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (599016417613862346041997530253796371500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04AtanP1 * (q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (599016417613862346041997530253796371500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (599016417613862346041997530253796371500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (599016417613862346041997530253796371500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P04AtanP1 * (q11EdgeS004G010082P04AtanDown ^ 2)) = q11EdgeS004G010082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04AtanDown ^ 2) 1 q11EdgeS004G010082P04AtanP1 q11EdgeS004G010082P04AtanP2 q11EdgeS004G010082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_59ac44352d38948b : q11EdgeS004G010082P04AtanP3 = N3.frac (463615650569713363276659281086416956175215204346772331713265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanP3_exact : (q11EdgeS004G010082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P04AtanP3 = N3.frac (463615650569713363276659281086416956175215204346772331713265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59ac44352d38948b
  have hBridge2 : q11EdgeS004G010082P04AtanP2 = N3.frac (599016417613862346041997530253796371500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff2c261e91640515
  have hBridge3 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge10 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (599016417613862346041997530253796371500625 : Int) * (773961509129402601225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (463615650569713363276659281086416956175215204346772331713265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04AtanP2 * (q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (463615650569713363276659281086416956175215204346772331713265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463615650569713363276659281086416956175215204346772331713265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (463615650569713363276659281086416956175215204346772331713265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P04AtanP2 * (q11EdgeS004G010082P04AtanDown ^ 2)) = q11EdgeS004G010082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04AtanDown ^ 2) 2 q11EdgeS004G010082P04AtanP2 q11EdgeS004G010082P04AtanP3 q11EdgeS004G010082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5dbd73be827d528c : q11EdgeS004G010082P04AtanP4 = N3.frac (358820668570945135491409964079141527105177226099990947448889885099383257714375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanP4_exact : (q11EdgeS004G010082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P04AtanP4 = N3.frac (358820668570945135491409964079141527105177226099990947448889885099383257714375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5dbd73be827d528c
  have hBridge2 : q11EdgeS004G010082P04AtanP3 = N3.frac (463615650569713363276659281086416956175215204346772331713265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59ac44352d38948b
  have hBridge3 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge10 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (463615650569713363276659281086416956175215204346772331713265625 : Int) * (773961509129402601225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (358820668570945135491409964079141527105177226099990947448889885099383257714375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04AtanP3 * (q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (358820668570945135491409964079141527105177226099990947448889885099383257714375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358820668570945135491409964079141527105177226099990947448889885099383257714375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (358820668570945135491409964079141527105177226099990947448889885099383257714375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P04AtanP3 * (q11EdgeS004G010082P04AtanDown ^ 2)) = q11EdgeS004G010082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04AtanDown ^ 2) 3 q11EdgeS004G010082P04AtanP3 q11EdgeS004G010082P04AtanP4 q11EdgeS004G010082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1661a0fabaa84846 : q11EdgeS004G010082P04AtanP5 = N3.frac (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanP5_exact : (q11EdgeS004G010082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P04AtanP5 = N3.frac (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1661a0fabaa84846
  have hBridge2 : q11EdgeS004G010082P04AtanP4 = N3.frac (358820668570945135491409964079141527105177226099990947448889885099383257714375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5dbd73be827d528c
  have hBridge3 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge10 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358820668570945135491409964079141527105177226099990947448889885099383257714375390625 : Int) * (773961509129402601225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04AtanP4 * (q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P04AtanP4 * (q11EdgeS004G010082P04AtanDown ^ 2)) = q11EdgeS004G010082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04AtanDown ^ 2) 4 q11EdgeS004G010082P04AtanP4 q11EdgeS004G010082P04AtanP5 q11EdgeS004G010082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_05fa5fbcc6bf570c : q11EdgeS004G010082P04AtanP6 = N3.frac (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanP6_exact : (q11EdgeS004G010082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P04AtanP6 = N3.frac (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_05fa5fbcc6bf570c
  have hBridge2 : q11EdgeS004G010082P04AtanP5 = N3.frac (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1661a0fabaa84846
  have hBridge3 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27820163715 : Int) * (-27820163715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (773961509129402601225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P04AtanDown ^ 2) = (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanDown) := pow_two q11EdgeS004G010082P04AtanDown
  have hBridge10 : (q11EdgeS004G010082P04AtanDown ^ 2) = N3.frac (773961509129402601225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277713386153989898507515016325676689737612092997111955795851306395193909980405429512044176748000478515625 : Int) * (773961509129402601225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P04AtanP5 * (q11EdgeS004G010082P04AtanDown ^ 2)) = N3.frac (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P04AtanP5 * (q11EdgeS004G010082P04AtanDown ^ 2)) = q11EdgeS004G010082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P04AtanDown ^ 2) 5 q11EdgeS004G010082P04AtanP5 q11EdgeS004G010082P04AtanP6 q11EdgeS004G010082P04AtanP5_exact hBridge19
def q11EdgeS004G010082P04AtanSeries : QI := ⟨((-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215 : Rat) / (1001 * 2 ^ 520)), ((-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G010082P04AtanShifted : QI := ⟨((718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357 : Rat) / (477313995361328125 * 2 ^ 520)), ((143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G010082P04AtanPositive : QI := ⟨((371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G010082P04AtanValue : QI := ⟨((1245137118007 : Rat) / 1099511627776), ((1245137118009 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3cf6d3b9a0fdbd37 : q11EdgeS004G010082P04AtanSeries.lo = N3.frac (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f00bf840c05409c2 : q11EdgeS004G010082P04AtanSeries.hi = N3.frac (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanSeries_exact : atser q11EdgeS004G010082P04AtanRatio = q11EdgeS004G010082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P04AtanRatio q11EdgeS004G010082P04AtanDown q11EdgeS004G010082P04AtanUp q11EdgeS004G010082P04AtanH0 q11EdgeS004G010082P04AtanP6 q11EdgeS004G010082P04AtanSeries
    q11EdgeS004G010082P04AtanDown_exact q11EdgeS004G010082P04AtanUp_exact q11EdgeS004G010082P04AtanH0_exact q11EdgeS004G010082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P04AtanDown = N3.frac (-27820163715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P04AtanUp = N3.frac (-13910081857) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082P04AtanH0 = N3.frac (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11113ff5b25f8e41
  have hBridge7 : q11EdgeS004G010082P04AtanP6 = N3.frac (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_05fa5fbcc6bf570c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27820163715 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27820163714 rfl
  have hBridge11 : q11EdgeS004G010082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-27820163715 : Int) * (198790825495901570508588101858977960290004687601071276797406816246325356089392432941213402895910519516015126379351034414177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-5530393310335977753074536807217862697844699287179233529887938515429693173562569659306715839316485756926243380289960972857003256987555 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanH0) = N3.frac (-5530393310335977753074536807217862697844699287179233529887938515429693173562569659306715839316485756926243380289960972857003256987555) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082P04AtanDown) = N3.frac (27820163715) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27820163715) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27820163715 : Int) * (214939471453178562782962361154826554558737974963087369503541266529776003026897316446677796069517062022980128315591601806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5979651284642996573750418900010231210253470047260661701437216307116818326486618892040738354509348186465116261931465549339831961669921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082P04AtanDown) * q11EdgeS004G010082P04AtanP6) = N3.frac (5979651284642996573750418900010231210253470047260661701437216307116818326486618892040738354509348186465116261931465549339831961669921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5979651284642996573750418900010231210253470047260661701437216307116818326486618892040738354509348186465116261931465549339831961669921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5979651284642996573750418900010231210253470047260661701437216307116818326486618892040738354509348186465116261931465549339831961669921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082P04AtanDown) * q11EdgeS004G010082P04AtanP6) / (13 : Rat)) = N3.frac (5979651284642996573750418900010231210253470047260661701437216307116818326486618892040738354509348186465116261931465549339831961669921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-5530393310335977753074536807217862697844699287179233529887938515429693173562569659306715839316485756926243380289960972857003256987555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5979651284642996573750418900010231210253470047260661701437216307116818326486618892040738354509348186465116261931465549339831961669921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanH0) - (((-q11EdgeS004G010082P04AtanDown) * q11EdgeS004G010082P04AtanP6) / (13 : Rat))) = N3.frac (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-5530393310335977753074536807217862697844699287179233529887938515429693173562569659306715839316485756926243380289960972857003256987555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5979651284642996573750418900010231210253470047260661701437216307116818326486618892040738354509348186465116261931465549339831961669921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-86915858451359393903178614198599159590405093613146083082383977387463981420516521807296634262219246305064521749935089152540183369509530923109809208119593331465 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanH0) + (((-q11EdgeS004G010082P04AtanDown) * q11EdgeS004G010082P04AtanP6) / (13 : Rat))) = N3.frac (-86915858451359393903178614198599159590405093613146083082383977387463981420516521807296634262219246305064521749935089152540183369509530923109809208119593331465) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13910081857 : Int) * 1099511627776 - (-27820163715 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G010082P04AtanUp - q11EdgeS004G010082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-86915858451359393903178614198599159590405093613146083082383977387463981420516521807296634262219246305064521749935089152540183369509530923109809208119593331465 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanH0) + (((-q11EdgeS004G010082P04AtanDown) * q11EdgeS004G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P04AtanUp - q11EdgeS004G010082P04AtanDown)) = N3.frac (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082P04AtanSeries.lo = N3.frac (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cf6d3b9a0fdbd37
  have hBridge53 : q11EdgeS004G010082P04AtanSeries.hi = N3.frac (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f00bf840c05409c2
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanH0) - (((-q11EdgeS004G010082P04AtanDown) * q11EdgeS004G010082P04AtanP6) / (13 : Rat))) = q11EdgeS004G010082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082P04AtanDown * q11EdgeS004G010082P04AtanH0) + (((-q11EdgeS004G010082P04AtanDown) * q11EdgeS004G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P04AtanUp - q11EdgeS004G010082P04AtanDown)) = q11EdgeS004G010082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d6943c0f0358387c : q11EdgeS004G010082P04AtanShifted.lo = N3.frac (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2dd9e4f64d978b2 : q11EdgeS004G010082P04AtanShifted.hi = N3.frac (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanShifted_exact : atanS q11EdgeS004G010082P04AtanReduced = q11EdgeS004G010082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P04AtanReduced q11EdgeS004G010082P04AtanRatio q11EdgeS004G010082P04AtanIndex q11EdgeS004G010082P04AtanSeries q11EdgeS004G010082P04AtanShifted
    q11EdgeS004G010082P04AtanIndex_exact q11EdgeS004G010082P04AtanRatio_exact q11EdgeS004G010082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P04AtanSeries.lo = N3.frac (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cf6d3b9a0fdbd37
  have hBridge9 : q11EdgeS004G010082P04AtanSeries.hi = N3.frac (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f00bf840c05409c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-86915858451359393904099480496434181062762658123747658688763011774742123322537853118592624284498185614438795456529528773255811273846976617708143330216761300215 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G010082P04AtanSeries.lo) = N3.frac (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-86915858448234523604312305974986180763382134141091736341576341265453965303931524696738048876478819895897966286804102394487655339991187499454841634527996865289 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G010082P04AtanSeries.hi) = N3.frac (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P04AtanShifted.lo = N3.frac (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6943c0f0358387c
  have hBridge21 : q11EdgeS004G010082P04AtanShifted.hi = N3.frac (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2dd9e4f64d978b2
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G010082P04AtanSeries.lo) = q11EdgeS004G010082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G010082P04AtanSeries.hi) = q11EdgeS004G010082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8f90f19484ac1e7f : q11EdgeS004G010082P04AtanPositive.lo = N3.frac (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ec7b1233191b2cd : q11EdgeS004G010082P04AtanPositive.hi = N3.frac (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P04AtanPositive_exact : atanP q11EdgeS004G010082P04AtanMagnitude = q11EdgeS004G010082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P04AtanMagnitude q11EdgeS004G010082P04AtanReduced q11EdgeS004G010082P04AtanShifted q11EdgeS004G010082P04AtanPositive
    q11EdgeS004G010082P04AtanReduced_exact q11EdgeS004G010082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P04AtanMagnitude = N3.frac (122196650042648326979) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (1 : Int) * 57281789493750000000 < (122196650042648326979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64914860548898326978 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P04AtanShifted.lo = N3.frac (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6943c0f0358387c
  have hBridge24 : q11EdgeS004G010082P04AtanShifted.hi = N3.frac (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2dd9e4f64d978b2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (143632800651493572483453777811797466254946200263049994486758098435571279542019719057706467993637228729371993426596050161981046039335665599844082845924149053310203678233951559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P04AtanShifted.hi) = N3.frac (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (718164003255977808142126693476433767936580516594735598820227897345908173463115898095779053715539748644195319901937157899360695161684572044620613523385516434709457406958931357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P04AtanShifted.lo) = N3.frac (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P04AtanPositive.lo = N3.frac (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f90f19484ac1e7f
  have hBridge46 : q11EdgeS004G010082P04AtanPositive.hi = N3.frac (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec7b1233191b2cd
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P04AtanShifted.hi) = q11EdgeS004G010082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P04AtanShifted.lo) = q11EdgeS004G010082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P04AtanValue_exact : atanI q11EdgeS004G010082P04AtanArgument = q11EdgeS004G010082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P04AtanArgument q11EdgeS004G010082P04AtanMagnitude q11EdgeS004G010082P04AtanPositive q11EdgeS004G010082P04AtanValue
    q11EdgeS004G010082P04AtanMagnitude_exact q11EdgeS004G010082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P04AtanArgument = N3.frac (122196650042648326979) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (122196650042648326979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122196650042648326979 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P04AtanPositive.lo = N3.frac (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f90f19484ac1e7f
  have hBridge10 : q11EdgeS004G010082P04AtanPositive.hi = N3.frac (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec7b1233191b2cd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1245137118007 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59778686036243843151017180990454494761256463672855886704125816077672160837573394642424332435362734091136655100953563028540168599336531888033572401012038363786796942925758464 rfl
  have hInt13 : (371064376647628581515945525029655832787930084490992817910748175490486879439862539889151441955249156859220824928911796380468492081991714298091556531378405260989461204702626489 : Int) * 1099511627776 < ((1245137118007 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267887713814159958037303107661988180375629405136054898723151649868750832182534528301391003806460272039667101980215200079482478780906595956604613210684499236213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P04AtanPositive.lo) = N3.frac (1245137118007) 1099511627776 := root129_rdn_cert (1245137118007 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1245137118009 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 298893441472208865324988632715712966805364007630090971366436061276575742367297593817884654464496227834656230587492933557942169770249598017967367577934248689444454360204443647 rfl
  have hInt17 : (1855321883239632961863061480727092822307508914391789530045725619004605391081977333287171070854394877372364155281647649966157089371981546522758149547633333332904821648016372323 : Int) * 1099511627776 ≤ (1245137118009 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1339438557779810140616612810546500408879065336414462955769951268455539222733242020901192026744618802819362554818350881982171067130966041205223560480548439310555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G010082P04AtanPositive.hi) = N3.frac (1245137118009) 1099511627776 := root129_rup_cert (1245137118009 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P04AtanValue.lo = N3.frac (1245137118007) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G010082P04AtanValue.hi = N3.frac (1245137118009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1245137118007 : Int) * 1099511627776 = (1245137118007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P04AtanPositive.lo) = q11EdgeS004G010082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1245137118009 : Int) * 1099511627776 = (1245137118009 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P04AtanPositive.hi) = q11EdgeS004G010082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P04 : EV := ⟨⟨((-31349803713 : Rat) / 1099511627776), ((-15674901855 : Rat) / 549755813888)⟩, ⟨((987468557367 : Rat) / 2199023255552), ((987468557369 : Rat) / 2199023255552)⟩, ⟨((1245137118007 : Rat) / 1099511627776), ((1245137118009 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G010082P04AtU_exact : edge q11EdgeS004G010082P04U q11EdgeS004G010082Y = q11EdgeS004G010082P04 := by
  refine q11Edge082_exact q11EdgeS004G010082P04U q11EdgeS004G010082Y q11EdgeS004G010082P04LogArgument q11EdgeS004G010082P04AtanArgument q11EdgeS004G010082P04LogValue q11EdgeS004G010082P04AtanValue q11EdgeS004G010082P04
    q11EdgeS004G010082P04LogArgument_exact q11EdgeS004G010082P04AtanArgument_exact q11EdgeS004G010082P04LogValue_exact q11EdgeS004G010082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P04U = N3.frac (122196650042648326979) (86133886866642605000) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (86133886866642605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86133886866642604999 rfl
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (122196650042648326979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122196650042648326979 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P04LogValue.lo = N3.frac (987468557367) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G010082P04LogValue.hi = N3.frac (987468557369) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (987468557367 : Int) * (2199023255552 : Int) = (987468557367 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.lo) = N3.frac (987468557367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (987468557369 : Int) * (2199023255552 : Int) = (987468557369 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.hi) = N3.frac (987468557369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P04AtanValue.lo = N3.frac (1245137118007) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G010082P04AtanValue.hi = N3.frac (1245137118009) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((987468557367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1211554698185 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1211554698185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (37882084062166415543833198592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (122196650042648326979 : Int) * (-1211554698185 : Int) * (37882084062166415543833198592000 : Int) = (-29609585092327772234227507566623 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.lo) - (1 : Rat))) = N3.frac (-29609585092327772234227507566623) (37882084062166415543833198592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (1245137118007 : Int) * (1183815126942700485744787456 : Int) = (891546028556644081736953125 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.lo) = N3.frac (891546028556644081736953125) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37882084062166415543833198592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (37882084062166415543833198592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-29609585092327772234227507566623 : Int) * 1183815126942700485744787456 + (891546028556644081736953125 : Int) * 37882084062166415543833198592000) * (37882084062166415543833198592000 : Int) = (-1080112178515161618645007566623 : Int) * 37882084062166415543833198592000 * 1183815126942700485744787456 := rfl
  have hBridge57 : ((q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.lo)) = N3.frac (-1080112178515161618645007566623) (37882084062166415543833198592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((987468557369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1211554698183 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1211554698183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (122196650042648326979 : Int) * (-1211554698183 : Int) * (189410420310832077719165992960000 : Int) = (-148047925461394467871052241179157 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.hi) - (1 : Rat))) = N3.frac (-148047925461394467871052241179157) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (1245137118009 : Int) * (1183815126942700485744787456 : Int) = (891546028558076126474296875 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.hi) = N3.frac (891546028558076126474296875) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-148047925461394467871052241179157 : Int) * 1183815126942700485744787456 + (891546028558076126474296875 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (-5400560892102287635164741179157 : Int) * 189410420310832077719165992960000 * 1183815126942700485744787456 := rfl
  have hBridge77 : ((q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.hi)) = N3.frac (-5400560892102287635164741179157) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37882084062166415543833198592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-31349803713 : Int) * 37882084062166415543833198592000 ≤ (-1080112178515161618645007566623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8395970827871702398656474775552 rfl
  have hInt80 : (-1080112178515161618645007566623 : Int) * 1099511627776 < ((-31349803713 : Int)+1) * 37882084062166415543833198592000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29486113234294713145176723816447 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.lo))) = N3.frac (-31349803713) 1099511627776 := root129_rdn_cert (-31349803713 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-31349803710 : Int)-1) * 189410420310832077719165992960000 < (-5400560892102287635164741179157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183800263144808270105757161095167 rfl
  have hInt84 : (-5400560892102287635164741179157 : Int) * 1099511627776 ≤ (-31349803710 : Int) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5610157166023807613408831864832 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.hi))) = N3.frac (-31349803710) 1099511627776 := root129_rup_cert (-31349803710 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P04.g.lo = N3.frac (-31349803713) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-31349803713 : Int) * 1099511627776 = (-31349803713 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.lo))) = q11EdgeS004G010082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P04.g.hi = N3.frac (-15674901855) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-31349803710 : Int) * 549755813888 = (-15674901855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P04AtanValue.hi))) = q11EdgeS004G010082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P04.l.lo = N3.frac (987468557367) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987468557367 : Int) * 2199023255552 = (987468557367 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.lo) = q11EdgeS004G010082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P04.l.hi = N3.frac (987468557369) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (987468557369 : Int) * 2199023255552 = (987468557369 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P04LogValue.hi) = q11EdgeS004G010082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P04.a.lo = N3.frac (1245137118007) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1245137118007 : Int) * 1099511627776 = (1245137118007 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G010082P04AtanValue.lo = q11EdgeS004G010082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P04.a.hi = N3.frac (1245137118009) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1245137118009 : Int) * 1099511627776 = (1245137118009 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G010082P04AtanValue.hi = q11EdgeS004G010082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P04_exact : edge (q11EdgeS004G010082X - pinnedEdge 4) q11EdgeS004G010082Y = q11EdgeS004G010082P04 := by
  rw [q11EdgeS004G010082P04U_exact]
  exact q11EdgeS004G010082P04AtU_exact

end Li2Lean.P0.Q11Data
end
