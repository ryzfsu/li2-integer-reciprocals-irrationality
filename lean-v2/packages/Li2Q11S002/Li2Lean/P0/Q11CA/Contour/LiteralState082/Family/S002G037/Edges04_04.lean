/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082P04U : Rat := ((8245244648349256840699 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082P04LogArgument : Rat := ((69054647733658510895326116998679046662808601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082P04AtanArgument : Rat := ((8245244648349256840699 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082P04U_exact : q11EdgeS002G037082X - pinnedEdge 4 = q11EdgeS002G037082P04U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (24 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (8245244648349256840699 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 4) = N3.frac (8245244648349256840699) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P04U = N3.frac (8245244648349256840699) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8245244648349256840699 : Int) * 5040830206232774005000 = (8245244648349256840699 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 4) = q11EdgeS002G037082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P04LogArgument_exact : q11EdgeS002G037082P04U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P04LogArgument := by
  have hBridge1 : q11EdgeS002G037082P04U = N3.frac (8245244648349256840699) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8245244648349256840699 : Int) * (8245244648349256840699 : Int) * (25409969168068750907205373797403740025000000 : Int) = (67984059311132060097223616998679046662808601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082P04U * q11EdgeS002G037082P04U) = N3.frac (67984059311132060097223616998679046662808601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04U ^ 2) = (q11EdgeS002G037082P04U * q11EdgeS002G037082P04U) := pow_two q11EdgeS002G037082P04U
  have hBridge8 : (q11EdgeS002G037082P04U ^ 2) = N3.frac (67984059311132060097223616998679046662808601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((67984059311132060097223616998679046662808601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (69054647733658510895326116998679046662808601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P04U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (69054647733658510895326116998679046662808601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P04LogArgument = N3.frac (69054647733658510895326116998679046662808601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69054647733658510895326116998679046662808601 : Int) * 25409969168068750907205373797403740025000000 = (69054647733658510895326116998679046662808601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082P04U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P04AtanArgument_exact : q11EdgeS002G037082P04U / q11EdgeS002G037082Y = q11EdgeS002G037082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P04U = N3.frac (8245244648349256840699) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8245244648349256840699 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (8245244648349256840699 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P04U / q11EdgeS002G037082Y) = N3.frac (8245244648349256840699) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P04AtanArgument = N3.frac (8245244648349256840699) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8245244648349256840699 : Int) * 1034692428950000000000 = (8245244648349256840699 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P04U / q11EdgeS002G037082Y) = q11EdgeS002G037082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P04LogK : Int := 2
def q11EdgeS002G037082P04LogDown : Rat := ((46688361043 : Rat) / 68719476736)
def q11EdgeS002G037082P04LogUp : Rat := ((747013776689 : Rat) / 1099511627776)
def q11EdgeS002G037082P04LogY : Rat := ((-22031115693 : Rat) / 115407837779)
theorem q11EdgeS002G037082P04LogK_exact : logRed q11EdgeS002G037082P04LogArgument = q11EdgeS002G037082P04LogK := by
  have hBridge1 : q11EdgeS002G037082P04LogArgument = N3.frac (69054647733658510895326116998679046662808601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11563272447815319863859137967515035940151401 : Int) * 69054647733658510895326116998679046662808601 + (-31424583802157158559487764025013733016979833 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P04LogArgument.num = (69054647733658510895326116998679046662808601 : Int) ∧ q11EdgeS002G037082P04LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (11563272447815319863859137967515035940151401) (-31424583802157158559487764025013733016979833) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69054647733658510895326116998679046662808601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69054647733658510895326116998679046662808601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69054647733658510895326116998679046662808601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50819938336137501814410747594807480050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69054647733658510895326116998679046662808601 : Int) * 1 * (50819938336137501814410747594807480050000000 : Int) = (69054647733658510895326116998679046662808601 : Int) * 25409969168068750907205373797403740025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P04LogArgument / pow2z (1 : Int)) = N3.frac (69054647733658510895326116998679046662808601) (50819938336137501814410747594807480050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50819938336137501814410747594807480050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50819938336137501814410747594807480049999999 rfl
  have hInt41 : (4 : Int) * 50819938336137501814410747594807480050000000 < (69054647733658510895326116998679046662808601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3884189856425525428335360616807219788425802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G037082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69054647733658510895326116998679046662808601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G037082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G037082P04LogDown_exact : rdn (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK) = q11EdgeS002G037082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogArgument = N3.frac (69054647733658510895326116998679046662808601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69054647733658510895326116998679046662808601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (69054647733658510895326116998679046662808601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK) = N3.frac (69054647733658510895326116998679046662808601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101639876672275003628821495189614960100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747013776688 : Int) * 101639876672275003628821495189614960100000000 ≤ (69054647733658510895326116998679046662808601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74438496531400003393726217163115336643301376 rfl
  have hInt18 : (69054647733658510895326116998679046662808601 : Int) * 1099511627776 < ((747013776688 : Int)+1) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27201380140875000235095278026499623456698623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK)) = N3.frac (747013776688) 1099511627776 := root129_rdn_cert (747013776688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P04LogDown = N3.frac (46688361043) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747013776688 : Int) * 68719476736 = (46688361043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK)) = q11EdgeS002G037082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P04LogUp_exact : rup (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK) = q11EdgeS002G037082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogArgument = N3.frac (69054647733658510895326116998679046662808601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69054647733658510895326116998679046662808601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (69054647733658510895326116998679046662808601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK) = N3.frac (69054647733658510895326116998679046662808601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101639876672275003628821495189614960100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747013776689 : Int)-1) * 101639876672275003628821495189614960100000000 < (69054647733658510895326116998679046662808601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74438496531400003393726217163115336643301375 rfl
  have hInt18 : (69054647733658510895326116998679046662808601 : Int) * 1099511627776 ≤ (747013776689 : Int) * 101639876672275003628821495189614960100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27201380140875000235095278026499623456698624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK)) = N3.frac (747013776689) 1099511627776 := root129_rup_cert (747013776689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P04LogUp = N3.frac (747013776689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747013776689 : Int) * 1099511627776 = (747013776689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P04LogArgument / pow2z q11EdgeS002G037082P04LogK)) = q11EdgeS002G037082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P04LogY_exact : logCoordinate q11EdgeS002G037082P04LogDown = q11EdgeS002G037082P04LogY := by
  have hBridge1 : q11EdgeS002G037082P04LogDown = N3.frac (46688361043) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46688361043 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-22031115693 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P04LogDown - (1 : Rat)) = N3.frac (-22031115693) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46688361043 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115407837779 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P04LogDown + (1 : Rat)) = N3.frac (115407837779) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22031115693 : Int) * 68719476736 * (115407837779 : Int) = (-22031115693 : Int) * 68719476736 * (115407837779 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P04LogDown - (1 : Rat)) / (q11EdgeS002G037082P04LogDown + (1 : Rat))) = N3.frac (-22031115693) (115407837779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P04LogDown = ((q11EdgeS002G037082P04LogDown - (1 : Rat)) / (q11EdgeS002G037082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P04LogDown = N3.frac (-22031115693) (115407837779) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt23 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22031115693 : Int) * 115407837779 = (-22031115693 : Int) * 115407837779 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P04LogDown = q11EdgeS002G037082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P04LogH0 : Rat := ((163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732 : Rat) / 161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385)
def q11EdgeS002G037082P04LogH1 : Rat := ((12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209 : Rat) / 36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955)
def q11EdgeS002G037082P04LogH2 : Rat := ((186803107353014265329058886933786343500649480962065564690357229834592 : Rat) / 909646296818425023294282864313978682035828528344333058013729301838585)
def q11EdgeS002G037082P04LogH3 : Rat := ((2008301872843418806181145040703703688289950375 : Rat) / 13659410054880503709124422203875070065711588637)
def q11EdgeS002G037082P04LogH4 : Rat := ((150876989757168934013492 : Rat) / 1318577933061573985631259)
def q11EdgeS002G037082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P04LogP1 : Rat := ((485370058678350870249 : Rat) / 13318969020823979652841)
def q11EdgeS002G037082P04LogP2 : Rat := ((235584093861425766934375112051575633322001 : Rat) / 177394935777668879339278210439935974879371281)
def q11EdgeS002G037082P04LogP3 : Rat := ((114345465461206343547352398142075370270079576681680701188048249 : Rat) / 2362717654073831229335799647568775797495658515180085864970725459321)
def q11EdgeS002G037082P04LogP4 : Rat := ((55499865280509065722182654527363979727913957964260192481623278830789499906950644001 : Rat) / 31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961)
def q11EdgeS002G037082P04LogP5 : Rat := ((26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249 : Rat) / 419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201)
def q11EdgeS002G037082P04LogP6 : Rat := ((13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001 : Rat) / 5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041)
theorem q11EdgeS002G037082P04LogH6_exact : hsum (q11EdgeS002G037082P04LogY ^ 2) 6 0 = q11EdgeS002G037082P04LogH6 := by
  have hBridge1 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt2 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge6 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge8 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P04LogH5_exact : hsum (q11EdgeS002G037082P04LogY ^ 2) 5 1 = q11EdgeS002G037082P04LogH5 := by
  have hBridge1 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt2 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge6 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge8 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485370058678350870249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13318969020823979652841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH6)) = q11EdgeS002G037082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 5 0 q11EdgeS002G037082P04LogH6 q11EdgeS002G037082P04LogH5 q11EdgeS002G037082P04LogH6_exact hBridge32
theorem q11EdgeS002G037082P04LogH4_exact : hsum (q11EdgeS002G037082P04LogY ^ 2) 4 2 = q11EdgeS002G037082P04LogH4 := by
  have hBridge1 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt2 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge6 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge8 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogH4 = N3.frac (150876989757168934013492) (1318577933061573985631259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146508659229063776181251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485370058678350870249 : Int) * (1 : Int) * (146508659229063776181251 : Int) = (485370058678350870249 : Int) * 13318969020823979652841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH5) = N3.frac (485370058678350870249) (146508659229063776181251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146508659229063776181251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1318577933061573985631259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146508659229063776181251 + (485370058678350870249 : Int) * 9) * (1318577933061573985631259 : Int) = (150876989757168934013492 : Int) * 9 * 146508659229063776181251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH5)) = N3.frac (150876989757168934013492) (1318577933061573985631259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1318577933061573985631259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1318577933061573985631259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150876989757168934013492 : Int) * 1318577933061573985631259 = (150876989757168934013492 : Int) * 1318577933061573985631259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH5)) = q11EdgeS002G037082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 4 1 q11EdgeS002G037082P04LogH5 q11EdgeS002G037082P04LogH4 q11EdgeS002G037082P04LogH5_exact hBridge32
theorem q11EdgeS002G037082P04LogH3_exact : hsum (q11EdgeS002G037082P04LogY ^ 2) 3 3 = q11EdgeS002G037082P04LogH3 := by
  have hBridge1 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt2 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge6 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge8 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogH3 = N3.frac (2008301872843418806181145040703703688289950375) (13659410054880503709124422203875070065711588637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P04LogH4 = N3.frac (150876989757168934013492) (1318577933061573985631259) := rfl
  have hInt19 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1318577933061573985631259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1951344293554357672732060314839295723673084091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485370058678350870249 : Int) * (150876989757168934013492 : Int) * (1951344293554357672732060314839295723673084091 : Int) = (8136797041294447635583532266343994945266612 : Int) * 13318969020823979652841 * 1318577933061573985631259 := rfl
  have hBridge23 : ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH4) = N3.frac (8136797041294447635583532266343994945266612) (1951344293554357672732060314839295723673084091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1951344293554357672732060314839295723673084091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13659410054880503709124422203875070065711588637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1951344293554357672732060314839295723673084091 + (8136797041294447635583532266343994945266612 : Int) * 7) * (13659410054880503709124422203875070065711588637 : Int) = (2008301872843418806181145040703703688289950375 : Int) * 7 * 1951344293554357672732060314839295723673084091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH4)) = N3.frac (2008301872843418806181145040703703688289950375) (13659410054880503709124422203875070065711588637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13659410054880503709124422203875070065711588637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13659410054880503709124422203875070065711588637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2008301872843418806181145040703703688289950375 : Int) * 13659410054880503709124422203875070065711588637 = (2008301872843418806181145040703703688289950375 : Int) * 13659410054880503709124422203875070065711588637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH4)) = q11EdgeS002G037082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 3 2 q11EdgeS002G037082P04LogH4 q11EdgeS002G037082P04LogH3 q11EdgeS002G037082P04LogH4_exact hBridge32
theorem q11EdgeS002G037082P04LogH2_exact : hsum (q11EdgeS002G037082P04LogY ^ 2) 2 4 = q11EdgeS002G037082P04LogH2 := by
  have hBridge1 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt2 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge6 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge8 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogH2 = N3.frac (186803107353014265329058886933786343500649480962065564690357229834592) (909646296818425023294282864313978682035828528344333058013729301838585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P04LogH3 = N3.frac (2008301872843418806181145040703703688289950375) (13659410054880503709124422203875070065711588637) := rfl
  have hInt19 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13659410054880503709124422203875070065711588637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181929259363685004658856572862795736407165705668866611602745860367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485370058678350870249 : Int) * (2008301872843418806181145040703703688289950375 : Int) * (181929259363685004658856572862795736407165705668866611602745860367717 : Int) = (974769597865852134040462814198121418696755058639790617522273893375 : Int) * 13318969020823979652841 * 13659410054880503709124422203875070065711588637 := rfl
  have hBridge23 : ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH3) = N3.frac (974769597865852134040462814198121418696755058639790617522273893375) (181929259363685004658856572862795736407165705668866611602745860367717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181929259363685004658856572862795736407165705668866611602745860367717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (909646296818425023294282864313978682035828528344333058013729301838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181929259363685004658856572862795736407165705668866611602745860367717 + (974769597865852134040462814198121418696755058639790617522273893375 : Int) * 5) * (909646296818425023294282864313978682035828528344333058013729301838585 : Int) = (186803107353014265329058886933786343500649480962065564690357229834592 : Int) * 5 * 181929259363685004658856572862795736407165705668866611602745860367717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH3)) = N3.frac (186803107353014265329058886933786343500649480962065564690357229834592) (909646296818425023294282864313978682035828528344333058013729301838585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (909646296818425023294282864313978682035828528344333058013729301838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (909646296818425023294282864313978682035828528344333058013729301838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186803107353014265329058886933786343500649480962065564690357229834592 : Int) * 909646296818425023294282864313978682035828528344333058013729301838585 = (186803107353014265329058886933786343500649480962065564690357229834592 : Int) * 909646296818425023294282864313978682035828528344333058013729301838585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH3)) = q11EdgeS002G037082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 2 3 q11EdgeS002G037082P04LogH3 q11EdgeS002G037082P04LogH2 q11EdgeS002G037082P04LogH3_exact hBridge32
theorem q11EdgeS002G037082P04LogH1_exact : hsum (q11EdgeS002G037082P04LogY ^ 2) 1 5 = q11EdgeS002G037082P04LogH1 := by
  have hBridge1 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt2 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge6 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge8 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogH1 = N3.frac (12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209) (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P04LogH2 = N3.frac (186803107353014265329058886933786343500649480962065564690357229834592) (909646296818425023294282864313978682035828528344333058013729301838585) := rfl
  have hInt19 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (909646296818425023294282864313978682035828528344333058013729301838585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12115550847231857490309878906421156151693117961097720606155690787506175238777406571318669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485370058678350870249 : Int) * (186803107353014265329058886933786343500649480962065564690357229834592 : Int) * (12115550847231857490309878906421156151693117961097720606155690787506175238777406571318669985 : Int) = (90668635177230810875727298775745804004219422966524879440888774249834682523320389523853408 : Int) * 13318969020823979652841 * 909646296818425023294282864313978682035828528344333058013729301838585 := rfl
  have hBridge23 : ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH2) = N3.frac (90668635177230810875727298775745804004219422966524879440888774249834682523320389523853408) (12115550847231857490309878906421156151693117961097720606155690787506175238777406571318669985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12115550847231857490309878906421156151693117961097720606155690787506175238777406571318669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12115550847231857490309878906421156151693117961097720606155690787506175238777406571318669985 + (90668635177230810875727298775745804004219422966524879440888774249834682523320389523853408 : Int) * 3) * (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 : Int) = (12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209 : Int) * 3 * 12115550847231857490309878906421156151693117961097720606155690787506175238777406571318669985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH2)) = N3.frac (12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209) (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209 : Int) * 36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 = (12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209 : Int) * 36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH2)) = q11EdgeS002G037082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 1 4 q11EdgeS002G037082P04LogH2 q11EdgeS002G037082P04LogH1 q11EdgeS002G037082P04LogH2_exact hBridge32
theorem q11EdgeS002G037082P04LogH0_exact : hsum (q11EdgeS002G037082P04LogY ^ 2) 0 6 = q11EdgeS002G037082P04LogH0 := by
  have hBridge1 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt2 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge6 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge8 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P04LogH0 = N3.frac (163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732) (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P04LogH1 = N3.frac (12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209) (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955) := rfl
  have hInt19 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485370058678350870249 : Int) * (12387556752763549922937060802748393563705776229997295244478357110255679286347367739890230209 : Int) * (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) = (2004183049323415263292629119376808808340432869538457419887435992785864735943852458282076707013549352002699717347 : Int) * 13318969020823979652841 * 36346652541695572470929636719263468455079353883293161818467072362518525716332219713956009955 := rfl
  have hBridge23 : ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH1) = N3.frac (2004183049323415263292629119376808808340432869538457419887435992785864735943852458282076707013549352002699717347) (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 + (2004183049323415263292629119376808808340432869538457419887435992785864735943852458282076707013549352002699717347 : Int) * 1) * (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) = (163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732 : Int) * 1 * 161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH1)) = N3.frac (163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732) (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732 : Int) * 161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 = (163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732 : Int) * 161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P04LogY ^ 2) * q11EdgeS002G037082P04LogH1)) = q11EdgeS002G037082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 0 5 q11EdgeS002G037082P04LogH1 q11EdgeS002G037082P04LogH0 q11EdgeS002G037082P04LogH1_exact hBridge32
theorem q11EdgeS002G037082P04LogP0_exact : (q11EdgeS002G037082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P04LogP0 := by
  have hBridge1 : q11EdgeS002G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P04LogP1_exact : (q11EdgeS002G037082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P04LogP1 := by
  have hBridge1 : q11EdgeS002G037082P04LogP1 = N3.frac (485370058678350870249) (13318969020823979652841) := rfl
  have hBridge2 : q11EdgeS002G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt4 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge8 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge10 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (485370058678350870249 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 1 * 13318969020823979652841 := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogP0 * (q11EdgeS002G037082P04LogY ^ 2)) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485370058678350870249 : Int) * 13318969020823979652841 = (485370058678350870249 : Int) * 13318969020823979652841 := rfl
  have hBridge19 : (q11EdgeS002G037082P04LogP0 * (q11EdgeS002G037082P04LogY ^ 2)) = q11EdgeS002G037082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 0 q11EdgeS002G037082P04LogP0 q11EdgeS002G037082P04LogP1 q11EdgeS002G037082P04LogP0_exact hBridge19
theorem q11EdgeS002G037082P04LogP2_exact : (q11EdgeS002G037082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P04LogP2 := by
  have hBridge1 : q11EdgeS002G037082P04LogP2 = N3.frac (235584093861425766934375112051575633322001) (177394935777668879339278210439935974879371281) := rfl
  have hBridge2 : q11EdgeS002G037082P04LogP1 = N3.frac (485370058678350870249) (13318969020823979652841) := rfl
  have hBridge3 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt4 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge8 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge10 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge9.trans hBridge8
  have hInt11 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177394935777668879339278210439935974879371281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485370058678350870249 : Int) * (485370058678350870249 : Int) * (177394935777668879339278210439935974879371281 : Int) = (235584093861425766934375112051575633322001 : Int) * 13318969020823979652841 * 13318969020823979652841 := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogP1 * (q11EdgeS002G037082P04LogY ^ 2)) = N3.frac (235584093861425766934375112051575633322001) (177394935777668879339278210439935974879371281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177394935777668879339278210439935974879371281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177394935777668879339278210439935974879371281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235584093861425766934375112051575633322001 : Int) * 177394935777668879339278210439935974879371281 = (235584093861425766934375112051575633322001 : Int) * 177394935777668879339278210439935974879371281 := rfl
  have hBridge19 : (q11EdgeS002G037082P04LogP1 * (q11EdgeS002G037082P04LogY ^ 2)) = q11EdgeS002G037082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 1 q11EdgeS002G037082P04LogP1 q11EdgeS002G037082P04LogP2 q11EdgeS002G037082P04LogP1_exact hBridge19
theorem q11EdgeS002G037082P04LogP3_exact : (q11EdgeS002G037082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P04LogP3 := by
  have hBridge1 : q11EdgeS002G037082P04LogP3 = N3.frac (114345465461206343547352398142075370270079576681680701188048249) (2362717654073831229335799647568775797495658515180085864970725459321) := rfl
  have hBridge2 : q11EdgeS002G037082P04LogP2 = N3.frac (235584093861425766934375112051575633322001) (177394935777668879339278210439935974879371281) := rfl
  have hBridge3 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt4 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge8 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge10 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge9.trans hBridge8
  have hInt11 : (177394935777668879339278210439935974879371281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2362717654073831229335799647568775797495658515180085864970725459321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235584093861425766934375112051575633322001 : Int) * (485370058678350870249 : Int) * (2362717654073831229335799647568775797495658515180085864970725459321 : Int) = (114345465461206343547352398142075370270079576681680701188048249 : Int) * 177394935777668879339278210439935974879371281 * 13318969020823979652841 := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogP2 * (q11EdgeS002G037082P04LogY ^ 2)) = N3.frac (114345465461206343547352398142075370270079576681680701188048249) (2362717654073831229335799647568775797495658515180085864970725459321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2362717654073831229335799647568775797495658515180085864970725459321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2362717654073831229335799647568775797495658515180085864970725459321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114345465461206343547352398142075370270079576681680701188048249 : Int) * 2362717654073831229335799647568775797495658515180085864970725459321 = (114345465461206343547352398142075370270079576681680701188048249 : Int) * 2362717654073831229335799647568775797495658515180085864970725459321 := rfl
  have hBridge19 : (q11EdgeS002G037082P04LogP2 * (q11EdgeS002G037082P04LogY ^ 2)) = q11EdgeS002G037082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 2 q11EdgeS002G037082P04LogP2 q11EdgeS002G037082P04LogP3 q11EdgeS002G037082P04LogP2_exact hBridge19
theorem q11EdgeS002G037082P04LogP4_exact : (q11EdgeS002G037082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P04LogP4 := by
  have hBridge1 : q11EdgeS002G037082P04LogP4 = N3.frac (55499865280509065722182654527363979727913957964260192481623278830789499906950644001) (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961) := rfl
  have hBridge2 : q11EdgeS002G037082P04LogP3 = N3.frac (114345465461206343547352398142075370270079576681680701188048249) (2362717654073831229335799647568775797495658515180085864970725459321) := rfl
  have hBridge3 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt4 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge8 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge10 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge9.trans hBridge8
  have hInt11 : (2362717654073831229335799647568775797495658515180085864970725459321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114345465461206343547352398142075370270079576681680701188048249 : Int) * (485370058678350870249 : Int) * (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 : Int) = (55499865280509065722182654527363979727913957964260192481623278830789499906950644001 : Int) * 2362717654073831229335799647568775797495658515180085864970725459321 * 13318969020823979652841 := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogP3 * (q11EdgeS002G037082P04LogY ^ 2)) = N3.frac (55499865280509065722182654527363979727913957964260192481623278830789499906950644001) (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55499865280509065722182654527363979727913957964260192481623278830789499906950644001 : Int) * 31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 = (55499865280509065722182654527363979727913957964260192481623278830789499906950644001 : Int) * 31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 := rfl
  have hBridge19 : (q11EdgeS002G037082P04LogP3 * (q11EdgeS002G037082P04LogY ^ 2)) = q11EdgeS002G037082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 3 q11EdgeS002G037082P04LogP3 q11EdgeS002G037082P04LogP4 q11EdgeS002G037082P04LogP3_exact hBridge19
theorem q11EdgeS002G037082P04LogP5_exact : (q11EdgeS002G037082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P04LogP5 := by
  have hBridge1 : q11EdgeS002G037082P04LogP5 = N3.frac (26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249) (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201) := rfl
  have hBridge2 : q11EdgeS002G037082P04LogP4 = N3.frac (55499865280509065722182654527363979727913957964260192481623278830789499906950644001) (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961) := rfl
  have hBridge3 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt4 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge8 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge10 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge9.trans hBridge8
  have hInt11 : (31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55499865280509065722182654527363979727913957964260192481623278830789499906950644001 : Int) * (485370058678350870249 : Int) * (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 : Int) = (26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249 : Int) * 31468963239563266208597088068626379614787319379474598977027768279236818802019237847580961 * 13318969020823979652841 := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogP4 * (q11EdgeS002G037082P04LogY ^ 2)) = N3.frac (26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249) (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249 : Int) * 419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 = (26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249 : Int) * 419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 := rfl
  have hBridge19 : (q11EdgeS002G037082P04LogP4 * (q11EdgeS002G037082P04LogY ^ 2)) = q11EdgeS002G037082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 4 q11EdgeS002G037082P04LogP4 q11EdgeS002G037082P04LogP5 q11EdgeS002G037082P04LogP4_exact hBridge19
theorem q11EdgeS002G037082P04LogP6_exact : (q11EdgeS002G037082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P04LogP6 := by
  have hBridge1 : q11EdgeS002G037082P04LogP6 = N3.frac (13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001) (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041) := rfl
  have hBridge2 : q11EdgeS002G037082P04LogP5 = N3.frac (26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249) (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201) := rfl
  have hBridge3 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hInt4 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge8 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge10 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge9.trans hBridge8
  have hInt11 : (419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26937972867841253410837192144917156790018697428528959174346560789627869890670465159514195939969341226249 : Int) * (485370058678350870249 : Int) * (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 : Int) = (13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001 : Int) * 419134146505191766367719004455262278960542108162794942384305008996962933108190288240855334612281388316421160201 * 13318969020823979652841 := rfl
  have hBridge15 : (q11EdgeS002G037082P04LogP5 * (q11EdgeS002G037082P04LogY ^ 2)) = N3.frac (13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001) (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001 : Int) * 5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 = (13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001 : Int) * 5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 := rfl
  have hBridge19 : (q11EdgeS002G037082P04LogP5 * (q11EdgeS002G037082P04LogY ^ 2)) = q11EdgeS002G037082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04LogY ^ 2) 5 q11EdgeS002G037082P04LogP5 q11EdgeS002G037082P04LogP6 q11EdgeS002G037082P04LogP5_exact hBridge19
def q11EdgeS002G037082P04LogPositive : QI := ⟨((1099244009353 : Rat) / 1099511627776), ((274811002849 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082P04LogPositive_exact : logPos q11EdgeS002G037082P04LogArgument q11EdgeS002G037082P04LogK = q11EdgeS002G037082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P04LogArgument q11EdgeS002G037082P04LogK q11EdgeS002G037082P04LogDown q11EdgeS002G037082P04LogUp q11EdgeS002G037082P04LogY q11EdgeS002G037082P04LogH0 q11EdgeS002G037082P04LogP6 q11EdgeS002G037082P04LogPositive
    q11EdgeS002G037082P04LogDown_exact q11EdgeS002G037082P04LogUp_exact q11EdgeS002G037082P04LogY_exact q11EdgeS002G037082P04LogH0_exact q11EdgeS002G037082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P04LogDown = N3.frac (46688361043) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G037082P04LogUp = N3.frac (747013776689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P04LogY = N3.frac (-22031115693) (115407837779) := rfl
  have hBridge7 : q11EdgeS002G037082P04LogH0 = N3.frac (163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732) (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385) := rfl
  have hBridge8 : q11EdgeS002G037082P04LogP6 = N3.frac (13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001) (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46688361043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46688361042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115407837779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115407837778 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22031115693 : Int) * 1 < (0 : Int) * 115407837779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22031115692 rfl
  have hBridge16 : q11EdgeS002G037082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082P04LogY) = N3.frac (22031115693) (115407837779) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22031115693) (115407837779))
  have hInt18 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22031115693 : Int) * (163370829453822245314864445834652786208149144512214510237844864456616593982597113431011380532741883853824846394732 : Int) * (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 : Int) = (-3599241644558529887588805818795567481436528582147573926683293155829623761374204634606455898516484417690383891480294637729276 : Int) * 115407837779 * 161366646404498830051571816715275977399808711642676052817957428463830729246653260972729303825728334501822146677385 := rfl
  have hBridge22 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0) = N3.frac (-3599241644558529887588805818795567481436528582147573926683293155829623761374204634606455898516484417690383891480294637729276) (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3599241644558529887588805818795567481436528582147573926683293155829623761374204634606455898516484417690383891480294637729276 : Int) * (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 : Int) = (-7198483289117059775177611637591134962873057164295147853366586311659247522748409269212911797032968835380767782960589275458552 : Int) * 1 * 18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) = N3.frac (-7198483289117059775177611637591134962873057164295147853366586311659247522748409269212911797032968835380767782960589275458552) (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644256719755007347323417101391731203918942886444652856464927632763952125245143259856292558599044988699630685060994048870850274340282823101747939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22031115693 : Int) * (13074885471539932840454810297159933615526649222489514526756260258378387034815423486560839062244373087153973435647241951966001 : Int) * (644256719755007347323417101391731203918942886444652856464927632763952125245143259856292558599044988699630685060994048870850274340282823101747939 : Int) = (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693 : Int) * 115407837779 * 5582434712872148413941884093460684954290143285959264938850385397999460818276693656590654238801177225715733899669546194061966425781041 := rfl
  have hBridge32 : ((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) = N3.frac (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693) (644256719755007347323417101391731203918942886444652856464927632763952125245143259856292558599044988699630685060994048870850274340282823101747939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115407837779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22031115693 : Int) * (-22031115693 : Int) * (13318969020823979652841 : Int) = (485370058678350870249 : Int) * 115407837779 * 115407837779 := rfl
  have hBridge37 : (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) = N3.frac (485370058678350870249) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082P04LogY ^ 2) = (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogY) := pow_two q11EdgeS002G037082P04LogY
  have hBridge39 : (q11EdgeS002G037082P04LogY ^ 2) = N3.frac (485370058678350870249) (13318969020823979652841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13318969020823979652841 - (485370058678350870249 : Int) * 1) * (13318969020823979652841 : Int) = (12833598962145628782592 : Int) * 1 * 13318969020823979652841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2)) = N3.frac (12833598962145628782592) (13318969020823979652841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (644256719755007347323417101391731203918942886444652856464927632763952125245143259856292558599044988699630685060994048870850274340282823101747939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13318969020823979652841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (620778707201445272603831356071967896751183871944966615938428825946870079290406677009508828661163942751636448807717667228971120891489074458656768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12833598962145628782592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693 : Int) * 13318969020823979652841 * (620778707201445272603831356071967896751183871944966615938428825946870079290406677009508828661163942751636448807717667228971120891489074458656768 : Int) = (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693 : Int) * 644256719755007347323417101391731203918942886444652856464927632763952125245143259856292558599044988699630685060994048870850274340282823101747939 * (12833598962145628782592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))) = N3.frac (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693) (620778707201445272603831356071967896751183871944966615938428825946870079290406677009508828661163942751636448807717667228971120891489074458656768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (620778707201445272603831356071967896751183871944966615938428825946870079290406677009508828661163942751636448807717667228971120891489074458656768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693 : Int) * (310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 : Int) = (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693 : Int) * 1 * 620778707201445272603831356071967896751183871944966615938428825946870079290406677009508828661163942751636448807717667228971120891489074458656768 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2)))) = N3.frac (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693) (310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G037082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G037082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G037082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747013776689 : Int) * 68719476736 - (46688361043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G037082P04LogUp - q11EdgeS002G037082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747013776688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46688361043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (747013776688 : Int) = (1 : Int) * 1099511627776 * (46688361043 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082P04LogUp - q11EdgeS002G037082P04LogDown) / q11EdgeS002G037082P04LogDown) = N3.frac (1) (747013776688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7198483289117059775177611637591134962873057164295147853366586311659247522748409269212911797032968835380767782960589275458552 : Int) * 310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 - (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693 : Int) * 18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915) * (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) = (-46191223945018586373602292649574523333755881345808766898976310130298928598727084322278001318876295412717051784392751473894340204810047116075735197 : Int) * 18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 * 310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) = N3.frac (-46191223945018586373602292649574523333755881345808766898976310130298928598727084322278001318876295412717051784392751473894340204810047116075735197) (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-46191223945018586373602292649574523333755881345808766898976310130298928598727084322278001318876295412717051784392751473894340204810047116075735197 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840) * (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 : Int) = (11393624797304946200650383713307216741043705415565448923077222926289437604080190971415902756496291411566163537646923349950265313135065267541195305404241176300531 : Int) * 119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) + ((q11EdgeS002G037082P04LogK : Rat) * L2.lo)) = N3.frac (11393624797304946200650383713307216741043705415565448923077222926289437604080190971415902756496291411566163537646923349950265313135065267541195305404241176300531) (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7198483289117059775177611637591134962873057164295147853366586311659247522748409269212911797032968835380767782960589275458552 : Int) * 310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 + (288054314496221119277510036395098206807867390145294992018371313764352317334749813733211276063459411721344760865393077780126116833553693 : Int) * 18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915) * (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) = (-46191223723216764211512030805891795309530262103750876487099166276153017000175799974520644744303612843853304758957285607541670314112937154239391587 : Int) * 18622975751191654594387090427444890630972794018888946517062866722281773969813030421002095238799259714710139083653191927927915 * 310389353600722636301915678035983948375591935972483307969214412973435039645203338504754414330581971375818224403858833614485560445744537229328384 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) = N3.frac (-46191223723216764211512030805891795309530262103750876487099166276153017000175799974520644744303612843853304758957285607541670314112937154239391587) (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747013776688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-46191223723216764211512030805891795309530262103750876487099166276153017000175799974520644744303612843853304758957285607541670314112937154239391587 : Int) * 747013776688 + (1 : Int) * 119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840) * (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) = (-46191223723056794067900892426869753912429321171546226577145421413059660763079386107126222630517898622657064497389904932573866579040013986298455907 : Int) * 119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 * 747013776688 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) + ((q11EdgeS002G037082P04LogUp - q11EdgeS002G037082P04LogDown) / q11EdgeS002G037082P04LogDown)) = N3.frac (-46191223723056794067900892426869753912429321171546226577145421413059660763079386107126222630517898622657064497389904932573866579040013986298455907) (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-46191223723056794067900892426869753912429321171546226577145421413059660763079386107126222630517898622657064497389904932573866579040013986298455907 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840) * (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 : Int) = (11393624818472872255217758898794708906731174444643956152126914556456261943258657130582365050968528365369097057586097492719111220209135666983909345353965687796749 : Int) * 119499901136278214976237536043853820124602895349406073568147548994772490263403285324330449517274058979690016395485650941576940771611646833291427840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) + ((q11EdgeS002G037082P04LogUp - q11EdgeS002G037082P04LogDown) / q11EdgeS002G037082P04LogDown)) + ((q11EdgeS002G037082P04LogK : Rat) * L2.hi)) = N3.frac (11393624818472872255217758898794708906731174444643956152126914556456261943258657130582365050968528365369097057586097492719111220209135666983909345353965687796749) (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1099244009353 : Int) * 11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 ≤ (11393624797304946200650383713307216741043705415565448923077222926289437604080190971415902756496291411566163537646923349950265313135065267541195305404241176300531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1661231156450124985373880459638923300046047655209665645024476609943562967176379471572006532209832849077256469598967388113636222487637521394665448281833583149056 rfl
  have hInt115 : (11393624797304946200650383713307216741043705415565448923077222926289437604080190971415902756496291411566163537646923349950265313135065267541195305404241176300531 : Int) * 1099511627776 < ((1099244009353 : Int)+1) * 11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9735167496225333443603850867785490392867283886748768800180024446229045433493031741762119894226978500761955604250295892905282842187850648589334551718166416850943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) + ((q11EdgeS002G037082P04LogK : Rat) * L2.lo))) = N3.frac (1099244009353) 1099511627776 := root129_rdn_cert (1099244009353 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1099244011396 : Int)-1) * 11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 < (11393624818472872255217758898794708906731174444643956152126914556456261943258657130582365050968528365369097057586097492719111220209135666983909345353965687796749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4596015292540102671908953042062728618718799684696246413001335508248066032286342585782943664084204509640915894306530535407284448417831742477356286254912030900223 rfl
  have hInt119 : (11393624818472872255217758898794708906731174444643956152126914556456261943258657130582365050968528365369097057586097492719111220209135666983909345353965687796749 : Int) * 1099511627776 ≤ (1099244011396 : Int) * 11396398652675458428977731327424413692913331541958434445204501056172608400669411213334126426436811349839212073849263281018919064675488169984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6800383360135355757068778285361685074194531857262188032203165547924542368383068627551182762352606840198296179542732745611634616257656427506643713745087969099776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) + ((q11EdgeS002G037082P04LogUp - q11EdgeS002G037082P04LogDown) / q11EdgeS002G037082P04LogDown)) + ((q11EdgeS002G037082P04LogK : Rat) * L2.hi))) = N3.frac (1099244011396) 1099511627776 := root129_rup_cert (1099244011396 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082P04LogPositive.lo = N3.frac (1099244009353) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G037082P04LogPositive.hi = N3.frac (274811002849) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1099244009353 : Int) * 1099511627776 = (1099244009353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) + ((q11EdgeS002G037082P04LogK : Rat) * L2.lo))) = q11EdgeS002G037082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1099244011396 : Int) * 274877906944 = (274811002849 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082P04LogY * q11EdgeS002G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P04LogY) * q11EdgeS002G037082P04LogP6) / ((1 : Rat) - (q11EdgeS002G037082P04LogY ^ 2))))) + ((q11EdgeS002G037082P04LogUp - q11EdgeS002G037082P04LogDown) / q11EdgeS002G037082P04LogDown)) + ((q11EdgeS002G037082P04LogK : Rat) * L2.hi))) = q11EdgeS002G037082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082P04LogValue : QI := ⟨((1099244009353 : Rat) / 1099511627776), ((274811002849 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082P04LogValue_exact : logI q11EdgeS002G037082P04LogArgument = q11EdgeS002G037082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P04LogArgument q11EdgeS002G037082P04LogK q11EdgeS002G037082P04LogPositive q11EdgeS002G037082P04LogValue q11EdgeS002G037082P04LogK_exact q11EdgeS002G037082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P04LogArgument = N3.frac (69054647733658510895326116998679046662808601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (69054647733658510895326116998679046662808601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69054647733658510895326116998679046662808600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P04LogPositive.lo = N3.frac (1099244009353) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082P04LogPositive.hi = N3.frac (274811002849) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G037082P04LogValue.lo = N3.frac (1099244009353) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082P04LogValue.hi = N3.frac (274811002849) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099244009353 : Int) * 1099511627776 = (1099244009353 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082P04LogPositive.lo = q11EdgeS002G037082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (274811002849 : Int) * 274877906944 = (274811002849 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G037082P04LogPositive.hi = q11EdgeS002G037082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P04AtanMagnitude : Rat := ((8245244648349256840699 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082P04AtanReduced : Rat := ((1034692428950000000000 : Rat) / 8245244648349256840699)
def q11EdgeS002G037082P04AtanRatio : Rat := ((-4106474932549256840699 : Rat) / 34015671022347027362796)
def q11EdgeS002G037082P04AtanDown : Rat := ((-132736377141 : Rat) / 1099511627776)
def q11EdgeS002G037082P04AtanUp : Rat := ((-33184094285 : Rat) / 274877906944)
def q11EdgeS002G037082P04AtanIndex : Nat := 1
theorem q11EdgeS002G037082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P04AtanArgument = q11EdgeS002G037082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P04AtanArgument = N3.frac (8245244648349256840699) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (8245244648349256840699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8245244648349256840699 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P04AtanMagnitude = N3.frac (8245244648349256840699) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8245244648349256840699 : Int) * 1034692428950000000000 = (8245244648349256840699 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082P04AtanArgument = q11EdgeS002G037082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P04AtanMagnitude = q11EdgeS002G037082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P04AtanMagnitude = N3.frac (8245244648349256840699) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (8245244648349256840699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7210552219399256840698 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (8245244648349256840699 : Int) = (1034692428950000000000 : Int) * 1 * (8245244648349256840699 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P04AtanMagnitude) = N3.frac (1034692428950000000000) (8245244648349256840699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P04AtanReduced = N3.frac (1034692428950000000000) (8245244648349256840699) := rfl
  have hInt14 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 8245244648349256840699 = (1034692428950000000000 : Int) * 8245244648349256840699 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P04AtanMagnitude) = q11EdgeS002G037082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P04AtanIndex_exact : atIdx q11EdgeS002G037082P04AtanReduced = q11EdgeS002G037082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P04AtanReduced = N3.frac (1034692428950000000000) (8245244648349256840699) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8245244648349256840699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8245244648349256840698 rfl
  have hInt12 : (1 : Int) * 8245244648349256840699 ≤ (1034692428950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32294783250743159301 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G037082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8245244648349256840699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8245244648349256840698 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1034692428950000000000 : Int) * 8 < (3 : Int) * 8245244648349256840699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16458194513447770522096 rfl
  have hBridge25 : q11EdgeS002G037082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G037082P04AtanIndex]
theorem q11EdgeS002G037082P04AtanRatio_exact : (q11EdgeS002G037082P04AtanReduced - (q11EdgeS002G037082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P04AtanReduced * ((q11EdgeS002G037082P04AtanIndex : Rat) / 4)) = q11EdgeS002G037082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P04AtanReduced = N3.frac (1034692428950000000000) (8245244648349256840699) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G037082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G037082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32980978593397027362796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 4 - (1 : Int) * 8245244648349256840699) * (32980978593397027362796 : Int) = (-4106474932549256840699 : Int) * 8245244648349256840699 * 4 := rfl
  have hBridge16 : (q11EdgeS002G037082P04AtanReduced - ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4106474932549256840699) (32980978593397027362796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (1 : Int) * (8245244648349256840699 : Int) = (258673107237500000000 : Int) * 8245244648349256840699 * 4 := rfl
  have hBridge22 : (q11EdgeS002G037082P04AtanReduced * ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (258673107237500000000) (8245244648349256840699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8245244648349256840699 + (258673107237500000000 : Int) * 1) * (8245244648349256840699 : Int) = (8503917755586756840699 : Int) * 1 * 8245244648349256840699 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P04AtanReduced * ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8503917755586756840699) (8245244648349256840699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32980978593397027362796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8245244648349256840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34015671022347027362796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8503917755586756840699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4106474932549256840699 : Int) * 8245244648349256840699 * (34015671022347027362796 : Int) = (-4106474932549256840699 : Int) * 32980978593397027362796 * (8503917755586756840699 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P04AtanReduced - ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P04AtanReduced * ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4106474932549256840699) (34015671022347027362796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P04AtanRatio = N3.frac (-4106474932549256840699) (34015671022347027362796) := rfl
  have hInt35 : (34015671022347027362796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34015671022347027362796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4106474932549256840699 : Int) * 34015671022347027362796 = (-4106474932549256840699 : Int) * 34015671022347027362796 := rfl
  have hBridge38 : ((q11EdgeS002G037082P04AtanReduced - ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P04AtanReduced * ((q11EdgeS002G037082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P04AtanDown_exact : rdn q11EdgeS002G037082P04AtanRatio = q11EdgeS002G037082P04AtanDown := by
  have hBridge1 : q11EdgeS002G037082P04AtanRatio = N3.frac (-4106474932549256840699) (34015671022347027362796) := rfl
  have hInt2 : 0 < (34015671022347027362796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-132736377141 : Int) * 34015671022347027362796 ≤ (-4106474932549256840699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17866868792275872590812 rfl
  have hInt4 : (-4106474932549256840699 : Int) * 1099511627776 < ((-132736377141 : Int)+1) * 34015671022347027362796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16148802230071154771983 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P04AtanRatio) = N3.frac (-132736377141) 1099511627776 := root129_rdn_cert (-132736377141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132736377141 : Int) * 1099511627776 = (-132736377141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P04AtanRatio) = q11EdgeS002G037082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P04AtanUp_exact : rup q11EdgeS002G037082P04AtanRatio = q11EdgeS002G037082P04AtanUp := by
  have hBridge1 : q11EdgeS002G037082P04AtanRatio = N3.frac (-4106474932549256840699) (34015671022347027362796) := rfl
  have hInt2 : 0 < (34015671022347027362796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-132736377140 : Int)-1) * 34015671022347027362796 < (-4106474932549256840699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17866868792275872590811 rfl
  have hInt4 : (-4106474932549256840699 : Int) * 1099511627776 ≤ (-132736377140 : Int) * 34015671022347027362796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16148802230071154771984 rfl
  have hBridge5 : (rup q11EdgeS002G037082P04AtanRatio) = N3.frac (-132736377140) 1099511627776 := root129_rup_cert (-132736377140 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P04AtanUp = N3.frac (-33184094285) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132736377140 : Int) * 274877906944 = (-33184094285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P04AtanRatio) = q11EdgeS002G037082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P04AtanH0 : Rat := ((989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G037082P04AtanH1 : Rat := ((815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G037082P04AtanH2 : Rat := ((134646829855172744423742616383148885749955062871451029383197477223097762277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G037082P04AtanH3 : Rat := ((15896457680799238482292013003157924888940115441495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G037082P04AtanH4 : Rat := ((13139613503412260835763007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P04AtanP1 : Rat := ((17618945816517787333881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082P04AtanP2 : Rat := ((310427251685389639815988983706919594170522161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082P04AtanP3 : Rat := ((5469400927415410041779850179786102973268012064043021555425816636841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082P04AtanP4 : Rat := ((96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082P04AtanP5 : Rat := ((1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082P04AtanP6 : Rat := ((29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082P04AtanH6_exact : hsum (-q11EdgeS002G037082P04AtanDown ^ 2) 6 0 = q11EdgeS002G037082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge8 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (-17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P04AtanH5_exact : hsum (-q11EdgeS002G037082P04AtanDown ^ 2) 5 1 = q11EdgeS002G037082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge8 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (-17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17618945816517787333881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH6)) = q11EdgeS002G037082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P04AtanDown ^ 2) 5 0 q11EdgeS002G037082P04AtanH6 q11EdgeS002G037082P04AtanH5 q11EdgeS002G037082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2518b8da676d02f2 : q11EdgeS002G037082P04AtanH4 = N3.frac (13139613503412260835763007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanH4_exact : hsum (-q11EdgeS002G037082P04AtanDown ^ 2) 4 2 = q11EdgeS002G037082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge8 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (-17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P04AtanH4 = N3.frac (13139613503412260835763007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2518b8da676d02f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17618945816517787333881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17618945816517787333881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH5) = N3.frac (-17618945816517787333881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17618945816517787333881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13139613503412260835763007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH5)) = N3.frac (13139613503412260835763007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13139613503412260835763007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13139613503412260835763007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH5)) = q11EdgeS002G037082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P04AtanDown ^ 2) 4 1 q11EdgeS002G037082P04AtanH5 q11EdgeS002G037082P04AtanH4 q11EdgeS002G037082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0fea93fbab2c205b : q11EdgeS002G037082P04AtanH3 = N3.frac (15896457680799238482292013003157924888940115441495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanH3_exact : hsum (-q11EdgeS002G037082P04AtanDown ^ 2) 3 3 = q11EdgeS002G037082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge8 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (-17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P04AtanH3 = N3.frac (15896457680799238482292013003157924888940115441495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fea93fbab2c205b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P04AtanH4 = N3.frac (13139613503412260835763007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2518b8da676d02f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17618945816517787333881 : Int) * (13139613503412260835763007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25722904262956231135502879531598332467877504463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH4) = N3.frac (-25722904262956231135502879531598332467877504463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25722904262956231135502879531598332467877504463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15896457680799238482292013003157924888940115441495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH4)) = N3.frac (15896457680799238482292013003157924888940115441495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15896457680799238482292013003157924888940115441495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15896457680799238482292013003157924888940115441495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH4)) = q11EdgeS002G037082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P04AtanDown ^ 2) 3 2 q11EdgeS002G037082P04AtanH4 q11EdgeS002G037082P04AtanH3 q11EdgeS002G037082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_35a750083c5aba92 : q11EdgeS002G037082P04AtanH2 = N3.frac (134646829855172744423742616383148885749955062871451029383197477223097762277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanH2_exact : hsum (-q11EdgeS002G037082P04AtanDown ^ 2) 2 4 = q11EdgeS002G037082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge8 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (-17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P04AtanH2 = N3.frac (134646829855172744423742616383148885749955062871451029383197477223097762277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35a750083c5aba92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P04AtanH3 = N3.frac (15896457680799238482292013003157924888940115441495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fea93fbab2c205b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17618945816517787333881 : Int) * (15896457680799238482292013003157924888940115441495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-280078826552569790834258234811167993752239437594326078433240055286792095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH3) = N3.frac (-280078826552569790834258234811167993752239437594326078433240055286792095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-280078826552569790834258234811167993752239437594326078433240055286792095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134646829855172744423742616383148885749955062871451029383197477223097762277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH3)) = N3.frac (134646829855172744423742616383148885749955062871451029383197477223097762277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134646829855172744423742616383148885749955062871451029383197477223097762277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134646829855172744423742616383148885749955062871451029383197477223097762277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH3)) = q11EdgeS002G037082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P04AtanDown ^ 2) 2 3 q11EdgeS002G037082P04AtanH3 q11EdgeS002G037082P04AtanH2 q11EdgeS002G037082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ceb4420847506c7b : q11EdgeS002G037082P04AtanH1 = N3.frac (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanH1_exact : hsum (-q11EdgeS002G037082P04AtanDown ^ 2) 1 5 = q11EdgeS002G037082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge8 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (-17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P04AtanH1 = N3.frac (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ceb4420847506c7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P04AtanH2 = N3.frac (134646829855172744423742616383148885749955062871451029383197477223097762277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35a750083c5aba92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17618945816517787333881 : Int) * (134646829855172744423742616383148885749955062871451029383197477223097762277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2372335199584178134368175830676641612542022789894914165219746612755832430859584796793224965807037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH2) = N3.frac (-2372335199584178134368175830676641612542022789894914165219746612755832430859584796793224965807037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2372335199584178134368175830676641612542022789894914165219746612755832430859584796793224965807037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH2)) = N3.frac (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH2)) = q11EdgeS002G037082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P04AtanDown ^ 2) 1 4 q11EdgeS002G037082P04AtanH2 q11EdgeS002G037082P04AtanH1 q11EdgeS002G037082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ef2cfa79b1624ab : q11EdgeS002G037082P04AtanH0 = N3.frac (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanH0_exact : hsum (-q11EdgeS002G037082P04AtanDown ^ 2) 0 6 = q11EdgeS002G037082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge8 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (-17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P04AtanH0 = N3.frac (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ef2cfa79b1624ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P04AtanH1 = N3.frac (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ceb4420847506c7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17618945816517787333881 : Int) * (815238003230797847318978829383247639284415172737626573933951779173287097132967857368460728573160649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4787878068829860042177957915008772335499952706807595840516711366553326620174080804854661076623361609299714077899737882923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH1) = N3.frac (-4787878068829860042177957915008772335499952706807595840516711366553326620174080804854661076623361609299714077899737882923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4787878068829860042177957915008772335499952706807595840516711366553326620174080804854661076623361609299714077899737882923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH1)) = N3.frac (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P04AtanDown ^ 2)) * q11EdgeS002G037082P04AtanH1)) = q11EdgeS002G037082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P04AtanDown ^ 2) 0 5 q11EdgeS002G037082P04AtanH1 q11EdgeS002G037082P04AtanH0 q11EdgeS002G037082P04AtanH1_exact hBridge33
theorem q11EdgeS002G037082P04AtanP0_exact : (q11EdgeS002G037082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_955cbd434b646071 : q11EdgeS002G037082P04AtanP1 = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanP1_exact : (q11EdgeS002G037082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P04AtanP1 = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_955cbd434b646071
  have hBridge2 : q11EdgeS002G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge10 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17618945816517787333881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04AtanP0 * (q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17618945816517787333881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17618945816517787333881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P04AtanP0 * (q11EdgeS002G037082P04AtanDown ^ 2)) = q11EdgeS002G037082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04AtanDown ^ 2) 0 q11EdgeS002G037082P04AtanP0 q11EdgeS002G037082P04AtanP1 q11EdgeS002G037082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c276e06250e80506 : q11EdgeS002G037082P04AtanP2 = N3.frac (310427251685389639815988983706919594170522161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanP2_exact : (q11EdgeS002G037082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P04AtanP2 = N3.frac (310427251685389639815988983706919594170522161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c276e06250e80506
  have hBridge2 : q11EdgeS002G037082P04AtanP1 = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_955cbd434b646071
  have hBridge3 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge10 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17618945816517787333881 : Int) * (17618945816517787333881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (310427251685389639815988983706919594170522161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04AtanP1 * (q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (310427251685389639815988983706919594170522161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310427251685389639815988983706919594170522161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (310427251685389639815988983706919594170522161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P04AtanP1 * (q11EdgeS002G037082P04AtanDown ^ 2)) = q11EdgeS002G037082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04AtanDown ^ 2) 1 q11EdgeS002G037082P04AtanP1 q11EdgeS002G037082P04AtanP2 q11EdgeS002G037082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ba4f18339f4bb44 : q11EdgeS002G037082P04AtanP3 = N3.frac (5469400927415410041779850179786102973268012064043021555425816636841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanP3_exact : (q11EdgeS002G037082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P04AtanP3 = N3.frac (5469400927415410041779850179786102973268012064043021555425816636841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ba4f18339f4bb44
  have hBridge2 : q11EdgeS002G037082P04AtanP2 = N3.frac (310427251685389639815988983706919594170522161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c276e06250e80506
  have hBridge3 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge10 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310427251685389639815988983706919594170522161 : Int) * (17618945816517787333881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5469400927415410041779850179786102973268012064043021555425816636841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04AtanP2 * (q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (5469400927415410041779850179786102973268012064043021555425816636841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5469400927415410041779850179786102973268012064043021555425816636841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5469400927415410041779850179786102973268012064043021555425816636841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P04AtanP2 * (q11EdgeS002G037082P04AtanDown ^ 2)) = q11EdgeS002G037082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04AtanDown ^ 2) 2 q11EdgeS002G037082P04AtanP2 q11EdgeS002G037082P04AtanP3 q11EdgeS002G037082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31b0c96309a4a493 : q11EdgeS002G037082P04AtanP4 = N3.frac (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanP4_exact : (q11EdgeS002G037082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P04AtanP4 = N3.frac (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b0c96309a4a493
  have hBridge2 : q11EdgeS002G037082P04AtanP3 = N3.frac (5469400927415410041779850179786102973268012064043021555425816636841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ba4f18339f4bb44
  have hBridge3 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge10 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5469400927415410041779850179786102973268012064043021555425816636841 : Int) * (17618945816517787333881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04AtanP3 * (q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P04AtanP3 * (q11EdgeS002G037082P04AtanDown ^ 2)) = q11EdgeS002G037082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04AtanDown ^ 2) 3 q11EdgeS002G037082P04AtanP3 q11EdgeS002G037082P04AtanP4 q11EdgeS002G037082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1494511d353a219 : q11EdgeS002G037082P04AtanP5 = N3.frac (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanP5_exact : (q11EdgeS002G037082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P04AtanP5 = N3.frac (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1494511d353a219
  have hBridge2 : q11EdgeS002G037082P04AtanP4 = N3.frac (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b0c96309a4a493
  have hBridge3 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge10 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96365078588944244973674170483936790200344665779791689658269284088920275673323075392109921 : Int) * (17618945816517787333881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04AtanP4 * (q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P04AtanP4 * (q11EdgeS002G037082P04AtanDown ^ 2)) = q11EdgeS002G037082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04AtanDown ^ 2) 4 q11EdgeS002G037082P04AtanP4 q11EdgeS002G037082P04AtanP5 q11EdgeS002G037082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59ba0f6acb3a84a2 : q11EdgeS002G037082P04AtanP6 = N3.frac (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanP6_exact : (q11EdgeS002G037082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P04AtanP6 = N3.frac (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_59ba0f6acb3a84a2
  have hBridge2 : q11EdgeS002G037082P04AtanP5 = N3.frac (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1494511d353a219
  have hBridge3 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132736377141 : Int) * (-132736377141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17618945816517787333881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P04AtanDown ^ 2) = (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanDown) := pow_two q11EdgeS002G037082P04AtanDown
  have hBridge10 : (q11EdgeS002G037082P04AtanDown ^ 2) = N3.frac (17618945816517787333881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1697851098263087005957998034322706088676504345033544480197532427535512675625218785668921149337876690657879533401 : Int) * (17618945816517787333881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P04AtanP5 * (q11EdgeS002G037082P04AtanDown ^ 2)) = N3.frac (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P04AtanP5 * (q11EdgeS002G037082P04AtanDown ^ 2)) = q11EdgeS002G037082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P04AtanDown ^ 2) 5 q11EdgeS002G037082P04AtanP5 q11EdgeS002G037082P04AtanP6 q11EdgeS002G037082P04AtanP5_exact hBridge19
def q11EdgeS002G037082P04AtanSeries : QI := ⟨((-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981 : Rat) / (5005 * 2 ^ 520)), ((-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G037082P04AtanShifted : QI := ⟨((204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211 : Rat) / (477313995361328125 * 2 ^ 520)), ((204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G037082P04AtanPositive : QI := ⟨((2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G037082P04AtanValue : QI := ⟨((1589849059781 : Rat) / 1099511627776), ((1589849059783 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f39adff69a44cc77 : q11EdgeS002G037082P04AtanSeries.lo = N3.frac (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dfc2d25c8fe4879 : q11EdgeS002G037082P04AtanSeries.hi = N3.frac (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanSeries_exact : atser q11EdgeS002G037082P04AtanRatio = q11EdgeS002G037082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P04AtanRatio q11EdgeS002G037082P04AtanDown q11EdgeS002G037082P04AtanUp q11EdgeS002G037082P04AtanH0 q11EdgeS002G037082P04AtanP6 q11EdgeS002G037082P04AtanSeries
    q11EdgeS002G037082P04AtanDown_exact q11EdgeS002G037082P04AtanUp_exact q11EdgeS002G037082P04AtanH0_exact q11EdgeS002G037082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P04AtanDown = N3.frac (-132736377141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P04AtanUp = N3.frac (-33184094285) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G037082P04AtanH0 = N3.frac (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ef2cfa79b1624ab
  have hBridge7 : q11EdgeS002G037082P04AtanP6 = N3.frac (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_59ba0f6acb3a84a2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-132736377141 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132736377140 rfl
  have hBridge11 : q11EdgeS002G037082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-132736377141 : Int) * (989378324994629946975350923306150799281436777532443456599287140901596007856309779127558799936229703493523007131608047066837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-131326494481618067441453012386787799098439383902894130018420643246465854467635133778802054814988752672522875125381558357254154865973017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanH0) = N3.frac (-131326494481618067441453012386787799098439383902894130018420643246465854467635133778802054814988752672522875125381558357254154865973017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G037082P04AtanDown) = N3.frac (132736377141) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-132736377141) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (132736377141 : Int) * (29914346504812547464364208109297993399344813922671561647728039937564048563510568647604501855159320742267846312552860023720580078459281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3970721979589353471738810785377589000609961843142200017148260494953211642968978130947801484455861754687048907780842590606757123297662493027695621 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G037082P04AtanDown) * q11EdgeS002G037082P04AtanP6) = N3.frac (3970721979589353471738810785377589000609961843142200017148260494953211642968978130947801484455861754687048907780842590606757123297662493027695621) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3970721979589353471738810785377589000609961843142200017148260494953211642968978130947801484455861754687048907780842590606757123297662493027695621 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3970721979589353471738810785377589000609961843142200017148260494953211642968978130947801484455861754687048907780842590606757123297662493027695621 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G037082P04AtanDown) * q11EdgeS002G037082P04AtanP6) / (13 : Rat)) = N3.frac (3970721979589353471738810785377589000609961843142200017148260494953211642968978130947801484455861754687048907780842590606757123297662493027695621) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-131326494481618067441453012386787799098439383902894130018420643246465854467635133778802054814988752672522875125381558357254154865973017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3970721979589353471738810785377589000609961843142200017148260494953211642968978130947801484455861754687048907780842590606757123297662493027695621 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanH0) - (((-q11EdgeS002G037082P04AtanDown) * q11EdgeS002G037082P04AtanP6) / (13 : Rat))) = N3.frac (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-131326494481618067441453012386787799098439383902894130018420643246465854467635133778802054814988752672522875125381558357254154865973017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3970721979589353471738810785377589000609961843142200017148260494953211642968978130947801484455861754687048907780842590606757123297662493027695621 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2063931869716451840150780891106549984139680235050619350961717043121373544030269619080943672129753403927562052678494472131490492177520592101501419691391487474811 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanH0) + (((-q11EdgeS002G037082P04AtanDown) * q11EdgeS002G037082P04AtanP6) / (13 : Rat))) = N3.frac (-2063931869716451840150780891106549984139680235050619350961717043121373544030269619080943672129753403927562052678494472131490492177520592101501419691391487474811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33184094285 : Int) * 1099511627776 - (-132736377141 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G037082P04AtanUp - q11EdgeS002G037082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2063931869716451840150780891106549984139680235050619350961717043121373544030269619080943672129753403927562052678494472131490492177520592101501419691391487474811 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanH0) + (((-q11EdgeS002G037082P04AtanDown) * q11EdgeS002G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P04AtanUp - q11EdgeS002G037082P04AtanDown)) = N3.frac (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G037082P04AtanSeries.lo = N3.frac (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39adff69a44cc77
  have hBridge53 : q11EdgeS002G037082P04AtanSeries.hi = N3.frac (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dfc2d25c8fe4879
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanH0) - (((-q11EdgeS002G037082P04AtanDown) * q11EdgeS002G037082P04AtanP6) / (13 : Rat))) = q11EdgeS002G037082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G037082P04AtanDown * q11EdgeS002G037082P04AtanH0) + (((-q11EdgeS002G037082P04AtanDown) * q11EdgeS002G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P04AtanUp - q11EdgeS002G037082P04AtanDown)) = q11EdgeS002G037082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_62440b50ff109f72 : q11EdgeS002G037082P04AtanShifted.lo = N3.frac (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9ad35b1a7ba8e22 : q11EdgeS002G037082P04AtanShifted.hi = N3.frac (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanShifted_exact : atanS q11EdgeS002G037082P04AtanReduced = q11EdgeS002G037082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P04AtanReduced q11EdgeS002G037082P04AtanRatio q11EdgeS002G037082P04AtanIndex q11EdgeS002G037082P04AtanSeries q11EdgeS002G037082P04AtanShifted
    q11EdgeS002G037082P04AtanIndex_exact q11EdgeS002G037082P04AtanRatio_exact q11EdgeS002G037082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G037082P04AtanSeries.lo = N3.frac (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f39adff69a44cc77
  have hBridge9 : q11EdgeS002G037082P04AtanSeries.hi = N3.frac (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dfc2d25c8fe4879
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2063931869719509296075064693279788868444420978581089021580936537134577704611383592046029785290583211070593066229603499790481740972287795086440619811022813102981 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G037082P04AtanSeries.lo) = N3.frac (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2063931869700827488656449349988485090004565437690347617257678862511323463447344633528150745201051271881729275362839538341227852029928874983226581823433505143931 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G037082P04AtanSeries.hi) = N3.frac (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G037082P04AtanShifted.lo = N3.frac (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62440b50ff109f72
  have hBridge21 : q11EdgeS002G037082P04AtanShifted.hi = N3.frac (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9ad35b1a7ba8e22
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G037082P04AtanSeries.lo) = q11EdgeS002G037082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G037082P04AtanSeries.hi) = q11EdgeS002G037082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G037082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d8f580edea02bfd8 : q11EdgeS002G037082P04AtanPositive.lo = N3.frac (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_659a0a27b64c58ae : q11EdgeS002G037082P04AtanPositive.hi = N3.frac (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P04AtanPositive_exact : atanP q11EdgeS002G037082P04AtanMagnitude = q11EdgeS002G037082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P04AtanMagnitude q11EdgeS002G037082P04AtanReduced q11EdgeS002G037082P04AtanShifted q11EdgeS002G037082P04AtanPositive
    q11EdgeS002G037082P04AtanReduced_exact q11EdgeS002G037082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P04AtanMagnitude = N3.frac (8245244648349256840699) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (8245244648349256840699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7210552219399256840698 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P04AtanShifted.lo = N3.frac (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62440b50ff109f72
  have hBridge24 : q11EdgeS002G037082P04AtanShifted.hi = N3.frac (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9ad35b1a7ba8e22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (204524501440121209273028543489241371282454116975222501300134524378793828421824807201850654444870317963600427730521288896106773736315868512698006276385452242796560274850142837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P04AtanShifted.hi) = N3.frac (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (204524501438339573277833759746312152984177220079800159249993075566264122922360939238908275092068307643915712281352650523979693106883830987741318965448725695428326306916771211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P04AtanShifted.lo) = N3.frac (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P04AtanPositive.lo = N3.frac (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8f580edea02bfd8
  have hBridge46 : q11EdgeS002G037082P04AtanPositive.hi = N3.frac (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_659a0a27b64c58ae
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P04AtanShifted.hi) = q11EdgeS002G037082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P04AtanShifted.lo) = q11EdgeS002G037082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P04AtanValue_exact : atanI q11EdgeS002G037082P04AtanArgument = q11EdgeS002G037082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P04AtanArgument q11EdgeS002G037082P04AtanMagnitude q11EdgeS002G037082P04AtanPositive q11EdgeS002G037082P04AtanValue
    q11EdgeS002G037082P04AtanMagnitude_exact q11EdgeS002G037082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P04AtanArgument = N3.frac (8245244648349256840699) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (8245244648349256840699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8245244648349256840699 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P04AtanPositive.lo = N3.frac (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8f580edea02bfd8
  have hBridge10 : q11EdgeS002G037082P04AtanPositive.hi = N3.frac (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_659a0a27b64c58ae
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1589849059781 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 900435133987913338000754741565406520304283584245816882916401857799805607506169309322819195242628538411912564582986393013578278263006778220326167442652958230328577462766665728 rfl
  have hInt13 : (2368961385055489560723967970718025123931927306794991560687396845251496966487586487532438895299561609979363664047017943816140916870321030976980190610127319328701764139832747403 : Int) * 1099511627776 < ((1589849059781 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 737896865264105667940846701696806855380145759798737044219985471932309357594370305396257485966486492242106220822857422526534958638208861002864760615829729769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P04AtanPositive.lo) = N3.frac (1589849059781) 1099511627776 := root129_rdn_cert (1589849059781 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1589849059783 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1221032636923650136107039198179566838467130072207673981531970385604819858006441299801892983653924579960667837658225490959392106827895576784919280799404616579257458715938258943 rfl
  have hInt17 : (2368961385057271196727354414457214437259912210906724969615960440784249441622732292144041849477866318372643762902232157341538091426782287579637444105570124072185952748058532469 : Int) * 1099511627776 ≤ (1589849059783 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 417299362328368869834562245082646537217299271836879945604416944127295107094098314917183697555190450693350947747618324580721130073320062438271647259078071420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G037082P04AtanPositive.hi) = N3.frac (1589849059783) 1099511627776 := root129_rup_cert (1589849059783 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P04AtanValue.lo = N3.frac (1589849059781) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G037082P04AtanValue.hi = N3.frac (1589849059783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1589849059781 : Int) * 1099511627776 = (1589849059781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P04AtanPositive.lo) = q11EdgeS002G037082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1589849059783 : Int) * 1099511627776 = (1589849059783 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P04AtanPositive.hi) = q11EdgeS002G037082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P04 : EV := ⟨⟨((-143278466469 : Rat) / 274877906944), ((-143278466051 : Rat) / 274877906944)⟩, ⟨((1099244009353 : Rat) / 2199023255552), ((274811002849 : Rat) / 549755813888)⟩, ⟨((1589849059781 : Rat) / 1099511627776), ((1589849059783 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G037082P04AtU_exact : edge q11EdgeS002G037082P04U q11EdgeS002G037082Y = q11EdgeS002G037082P04 := by
  refine q11Edge082_exact q11EdgeS002G037082P04U q11EdgeS002G037082Y q11EdgeS002G037082P04LogArgument q11EdgeS002G037082P04AtanArgument q11EdgeS002G037082P04LogValue q11EdgeS002G037082P04AtanValue q11EdgeS002G037082P04
    q11EdgeS002G037082P04LogArgument_exact q11EdgeS002G037082P04AtanArgument_exact q11EdgeS002G037082P04LogValue_exact q11EdgeS002G037082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P04U = N3.frac (8245244648349256840699) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (8245244648349256840699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8245244648349256840699 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P04LogValue.lo = N3.frac (1099244009353) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082P04LogValue.hi = N3.frac (274811002849) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1099244009353 : Int) * (2199023255552 : Int) = (1099244009353 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.lo) = N3.frac (1099244009353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (274811002849 : Int) * (549755813888 : Int) = (274811002849 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.hi) = N3.frac (274811002849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P04AtanValue.lo = N3.frac (1589849059781) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G037082P04AtanValue.hi = N3.frac (1589849059783) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1099244009353 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1099779246199 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1099779246199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8245244648349256840699 : Int) * (-1099779246199 : Int) * (11084902850794854253994977525760000 : Int) = (-9067948944087884517945790444253101 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9067948944087884517945790444253101) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (1589849059781 : Int) * (8660080352183479885933576192 : Int) = (2570319977076057257906171875 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.lo) = N3.frac (2570319977076057257906171875) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9067948944087884517945790444253101 : Int) * 8660080352183479885933576192 + (2570319977076057257906171875 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (-5777939373430531227825890444253101 : Int) * 11084902850794854253994977525760000 * 8660080352183479885933576192 := rfl
  have hBridge57 : ((q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.lo)) = N3.frac (-5777939373430531227825890444253101) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((274811002849 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-274944811039 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.hi) - (1 : Rat)) = N3.frac (-274944811039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8245244648349256840699 : Int) * (-274944811039 : Int) * (2771225712698713563498744381440000 : Int) = (-2266987231810712425342064679676261 : Int) * 5040830206232774005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2266987231810712425342064679676261) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (1589849059783 : Int) * (8660080352183479885933576192 : Int) = (2570319977079290671746640625 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.hi) = N3.frac (2570319977079290671746640625) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2266987231810712425342064679676261 : Int) * 8660080352183479885933576192 + (2570319977079290671746640625 : Int) * 2771225712698713563498744381440000) * (2771225712698713563498744381440000 : Int) = (-1444484839145339410383139679676261 : Int) * 2771225712698713563498744381440000 * 8660080352183479885933576192 := rfl
  have hBridge77 : ((q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.hi)) = N3.frac (-1444484839145339410383139679676261) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-573113865876 : Int) * 11084902850794854253994977525760000 ≤ (-5777939373430531227825890444253101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7287225351800878998680109920026624 rfl
  have hInt80 : (-5777939373430531227825890444253101 : Int) * 1099511627776 < ((-573113865876 : Int)+1) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3797677498993975255314867605733375 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.lo))) = N3.frac (-573113865876) 1099511627776 := root129_rdn_cert (-573113865876 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771225712698713563498744381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-573113864204 : Int)-1) * 2771225712698713563498744381440000 < (-1444484839145339410383139679676261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2569209554841047086189925539774463 rfl
  have hInt84 : (-1444484839145339410383139679676261 : Int) * 1099511627776 ≤ (-573113864204 : Int) * 2771225712698713563498744381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202016157857666477308818841665536 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.hi))) = N3.frac (-573113864204) 1099511627776 := root129_rup_cert (-573113864204 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P04.g.lo = N3.frac (-143278466469) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-573113865876 : Int) * 274877906944 = (-143278466469 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.lo))) = q11EdgeS002G037082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P04.g.hi = N3.frac (-143278466051) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-573113864204 : Int) * 274877906944 = (-143278466051 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P04AtanValue.hi))) = q11EdgeS002G037082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P04.l.lo = N3.frac (1099244009353) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1099244009353 : Int) * 2199023255552 = (1099244009353 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.lo) = q11EdgeS002G037082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P04.l.hi = N3.frac (274811002849) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (274811002849 : Int) * 549755813888 = (274811002849 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P04LogValue.hi) = q11EdgeS002G037082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P04.a.lo = N3.frac (1589849059781) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1589849059781 : Int) * 1099511627776 = (1589849059781 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G037082P04AtanValue.lo = q11EdgeS002G037082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P04.a.hi = N3.frac (1589849059783) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1589849059783 : Int) * 1099511627776 = (1589849059783 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G037082P04AtanValue.hi = q11EdgeS002G037082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P04_exact : edge (q11EdgeS002G037082X - pinnedEdge 4) q11EdgeS002G037082Y = q11EdgeS002G037082P04 := by
  rw [q11EdgeS002G037082P04U_exact]
  exact q11EdgeS002G037082P04AtU_exact

end Li2Lean.P0.Q11Data
end
