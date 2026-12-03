/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082P06U : Rat := ((27200151325216937361 : Rat) / 19764773452254445000)
def q11EdgeS003G011082P06LogArgument : Rat := ((763766598051566632166804993468597644321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082P06AtanArgument : Rat := ((27200151325216937361 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082P06U_exact : q11EdgeS003G011082X - pinnedEdge 6 = q11EdgeS003G011082P06U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (32 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (27200151325216937361 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 6) = N3.frac (27200151325216937361) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P06U = N3.frac (27200151325216937361) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27200151325216937361 : Int) * 19764773452254445000 = (27200151325216937361 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 6) = q11EdgeS003G011082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P06LogArgument_exact : q11EdgeS003G011082P06U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P06LogArgument := by
  have hBridge1 : q11EdgeS003G011082P06U = N3.frac (27200151325216937361) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27200151325216937361 : Int) * (27200151325216937361 : Int) * (390646269618942091866053022258025000000 : Int) = (739848232114700713719539368468597644321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082P06U * q11EdgeS003G011082P06U) = N3.frac (739848232114700713719539368468597644321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06U ^ 2) = (q11EdgeS003G011082P06U * q11EdgeS003G011082P06U) := pow_two q11EdgeS003G011082P06U
  have hBridge8 : (q11EdgeS003G011082P06U ^ 2) = N3.frac (739848232114700713719539368468597644321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((739848232114700713719539368468597644321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (763766598051566632166804993468597644321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P06U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (763766598051566632166804993468597644321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P06LogArgument = N3.frac (763766598051566632166804993468597644321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (763766598051566632166804993468597644321 : Int) * 390646269618942091866053022258025000000 = (763766598051566632166804993468597644321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082P06U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P06AtanArgument_exact : q11EdgeS003G011082P06U / q11EdgeS003G011082Y = q11EdgeS003G011082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P06U = N3.frac (27200151325216937361) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27200151325216937361 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (27200151325216937361 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P06U / q11EdgeS003G011082Y) = N3.frac (27200151325216937361) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P06AtanArgument = N3.frac (27200151325216937361) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27200151325216937361 : Int) * 4890640646875000000 = (27200151325216937361 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082P06U / q11EdgeS003G011082Y) = q11EdgeS003G011082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P06LogK : Int := 1
def q11EdgeS003G011082P06LogDown : Rat := ((33588981291 : Rat) / 34359738368)
def q11EdgeS003G011082P06LogUp : Rat := ((1074847401313 : Rat) / 1099511627776)
def q11EdgeS003G011082P06LogY : Rat := ((-770757077 : Rat) / 67948719659)
theorem q11EdgeS003G011082P06LogK_exact : logRed q11EdgeS003G011082P06LogArgument = q11EdgeS003G011082P06LogK := by
  have hBridge1 : q11EdgeS003G011082P06LogArgument = N3.frac (763766598051566632166804993468597644321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-61291924408194628377348682913894389919 : Int) * 763766598051566632166804993468597644321 + (119834049967875810416345420091324571554 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P06LogArgument.num = (763766598051566632166804993468597644321 : Int) ∧ q11EdgeS003G011082P06LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (-61291924408194628377348682913894389919) (119834049967875810416345420091324571554) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 763766598051566632166804993468597644321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (763766598051566632166804993468597644321 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 763766598051566632166804993468597644321 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781292539237884183732106044516050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (763766598051566632166804993468597644321 : Int) * 1 * (781292539237884183732106044516050000000 : Int) = (763766598051566632166804993468597644321 : Int) * 390646269618942091866053022258025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P06LogArgument / pow2z (1 : Int)) = N3.frac (763766598051566632166804993468597644321) (781292539237884183732106044516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781292539237884183732106044516050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781292539237884183732106044516049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (763766598051566632166804993468597644321 : Int) * 3 ≤ (4 : Int) * 781292539237884183732106044516050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833870362796836838428009197658407067037 rfl
  have hBridge42 : (q11EdgeS003G011082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781292539237884183732106044516050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781292539237884183732106044516049999999 rfl
  have hInt45 : (2 : Int) * 781292539237884183732106044516050000000 ≤ (763766598051566632166804993468597644321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 728714715678931529036202891373692932963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 763766598051566632166804993468597644321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G011082P06LogDown_exact : rdn (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK) = q11EdgeS003G011082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogArgument = N3.frac (763766598051566632166804993468597644321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781292539237884183732106044516050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (763766598051566632166804993468597644321 : Int) * 1 * (781292539237884183732106044516050000000 : Int) = (763766598051566632166804993468597644321 : Int) * 390646269618942091866053022258025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK) = N3.frac (763766598051566632166804993468597644321) (781292539237884183732106044516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781292539237884183732106044516050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1074847401312 : Int) * 781292539237884183732106044516050000000 ≤ (763766598051566632166804993468597644321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322329854969472792939113072324192260096 rfl
  have hInt18 : (763766598051566632166804993468597644321 : Int) * 1099511627776 < ((1074847401312 : Int)+1) * 781292539237884183732106044516050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458962684268411390792992972191857739903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK)) = N3.frac (1074847401312) 1099511627776 := root129_rdn_cert (1074847401312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P06LogDown = N3.frac (33588981291) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1074847401312 : Int) * 34359738368 = (33588981291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK)) = q11EdgeS003G011082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P06LogUp_exact : rup (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK) = q11EdgeS003G011082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogArgument = N3.frac (763766598051566632166804993468597644321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781292539237884183732106044516050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (763766598051566632166804993468597644321 : Int) * 1 * (781292539237884183732106044516050000000 : Int) = (763766598051566632166804993468597644321 : Int) * 390646269618942091866053022258025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK) = N3.frac (763766598051566632166804993468597644321) (781292539237884183732106044516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781292539237884183732106044516050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1074847401313 : Int)-1) * 781292539237884183732106044516050000000 < (763766598051566632166804993468597644321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322329854969472792939113072324192260095 rfl
  have hInt18 : (763766598051566632166804993468597644321 : Int) * 1099511627776 ≤ (1074847401313 : Int) * 781292539237884183732106044516050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458962684268411390792992972191857739904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK)) = N3.frac (1074847401313) 1099511627776 := root129_rup_cert (1074847401313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P06LogUp = N3.frac (1074847401313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1074847401313 : Int) * 1099511627776 = (1074847401313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P06LogArgument / pow2z q11EdgeS003G011082P06LogK)) = q11EdgeS003G011082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P06LogY_exact : logCoordinate q11EdgeS003G011082P06LogDown = q11EdgeS003G011082P06LogY := by
  have hBridge1 : q11EdgeS003G011082P06LogDown = N3.frac (33588981291) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((33588981291 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-770757077 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P06LogDown - (1 : Rat)) = N3.frac (-770757077) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((33588981291 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (67948719659 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P06LogDown + (1 : Rat)) = N3.frac (67948719659) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-770757077 : Int) * 34359738368 * (67948719659 : Int) = (-770757077 : Int) * 34359738368 * (67948719659 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P06LogDown - (1 : Rat)) / (q11EdgeS003G011082P06LogDown + (1 : Rat))) = N3.frac (-770757077) (67948719659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P06LogDown = ((q11EdgeS003G011082P06LogDown - (1 : Rat)) / (q11EdgeS003G011082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P06LogDown = N3.frac (-770757077) (67948719659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt23 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-770757077 : Int) * 67948719659 = (-770757077 : Int) * 67948719659 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P06LogDown = q11EdgeS003G011082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P06LogH0 : Rat := ((7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068 : Rat) / 7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465)
def q11EdgeS003G011082P06LogH1 : Rat := ((524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907 : Rat) / 1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265)
def q11EdgeS003G011082P06LogH2 : Rat := ((68212005459286911162744448474953430858541033373773424372429177390688 : Rat) / 341028681535183362713856659046286888493800509808235015236448705782065)
def q11EdgeS003G011082P06LogH3 : Rat := ((2110589487340554508665187313022715691729138495 : Rat) / 14772647874780443996629122456279698033240135973)
def q11EdgeS003G011082P06LogH4 : Rat := ((50792660134516814094452 : Rat) / 457085821826439934551819)
def q11EdgeS003G011082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P06LogP1 : Rat := ((594066471745583929 : Rat) / 4617028503297373076281)
def q11EdgeS003G011082P06LogP2 : Rat := ((352914972852246668626584513183077041 : Rat) / 21316952200260380947516771221182825444790961)
def q11EdgeS003G011082P06LogP3 : Rat := ((209654952748522714914607886201693469857583187538474089 : Rat) / 98420975912029830509049540850299246318557145687802313199552296041)
def q11EdgeS003G011082P06LogP4 : Rat := ((124548978063302003117213088036389881150682820519972422186449268941315681 : Rat) / 454412451108185896424079239878409566504280222852071921982142545154729774728648987303521)
def q11EdgeS003G011082P06LogP5 : Rat := ((73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649 : Rat) / 2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401)
def q11EdgeS003G011082P06LogP6 : Rat := ((43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921 : Rat) / 9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681)
theorem q11EdgeS003G011082P06LogH6_exact : hsum (q11EdgeS003G011082P06LogY ^ 2) 6 0 = q11EdgeS003G011082P06LogH6 := by
  have hBridge1 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt2 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge6 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge8 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P06LogH5_exact : hsum (q11EdgeS003G011082P06LogY ^ 2) 5 1 = q11EdgeS003G011082P06LogH5 := by
  have hBridge1 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt2 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge6 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge8 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (594066471745583929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4617028503297373076281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH6)) = q11EdgeS003G011082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 5 0 q11EdgeS003G011082P06LogH6 q11EdgeS003G011082P06LogH5 q11EdgeS003G011082P06LogH6_exact hBridge32
theorem q11EdgeS003G011082P06LogH4_exact : hsum (q11EdgeS003G011082P06LogY ^ 2) 4 2 = q11EdgeS003G011082P06LogH4 := by
  have hBridge1 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt2 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge6 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge8 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogH4 = N3.frac (50792660134516814094452) (457085821826439934551819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50787313536271103839091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (594066471745583929 : Int) * (1 : Int) * (50787313536271103839091 : Int) = (594066471745583929 : Int) * 4617028503297373076281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH5) = N3.frac (594066471745583929) (50787313536271103839091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50787313536271103839091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457085821826439934551819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50787313536271103839091 + (594066471745583929 : Int) * 9) * (457085821826439934551819 : Int) = (50792660134516814094452 : Int) * 9 * 50787313536271103839091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH5)) = N3.frac (50792660134516814094452) (457085821826439934551819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457085821826439934551819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457085821826439934551819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50792660134516814094452 : Int) * 457085821826439934551819 = (50792660134516814094452 : Int) * 457085821826439934551819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH5)) = q11EdgeS003G011082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 4 1 q11EdgeS003G011082P06LogH5 q11EdgeS003G011082P06LogH4 q11EdgeS003G011082P06LogH5_exact hBridge32
theorem q11EdgeS003G011082P06LogH3_exact : hsum (q11EdgeS003G011082P06LogY ^ 2) 3 3 = q11EdgeS003G011082P06LogH3 := by
  have hBridge1 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt2 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge6 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge8 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogH3 = N3.frac (2110589487340554508665187313022715691729138495) (14772647874780443996629122456279698033240135973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P06LogH4 = N3.frac (50792660134516814094452) (457085821826439934551819) := rfl
  have hInt19 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457085821826439934551819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2110378267825777713804160350897099719034305139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (594066471745583929 : Int) * (50792660134516814094452 : Int) * (2110378267825777713804160350897099719034305139 : Int) = (30174216396684980146708875087996099261908 : Int) * 4617028503297373076281 * 457085821826439934551819 := rfl
  have hBridge23 : ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH4) = N3.frac (30174216396684980146708875087996099261908) (2110378267825777713804160350897099719034305139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2110378267825777713804160350897099719034305139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14772647874780443996629122456279698033240135973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2110378267825777713804160350897099719034305139 + (30174216396684980146708875087996099261908 : Int) * 7) * (14772647874780443996629122456279698033240135973 : Int) = (2110589487340554508665187313022715691729138495 : Int) * 7 * 2110378267825777713804160350897099719034305139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH4)) = N3.frac (2110589487340554508665187313022715691729138495) (14772647874780443996629122456279698033240135973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14772647874780443996629122456279698033240135973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14772647874780443996629122456279698033240135973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2110589487340554508665187313022715691729138495 : Int) * 14772647874780443996629122456279698033240135973 = (2110589487340554508665187313022715691729138495 : Int) * 14772647874780443996629122456279698033240135973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH4)) = q11EdgeS003G011082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 3 2 q11EdgeS003G011082P06LogH4 q11EdgeS003G011082P06LogH3 q11EdgeS003G011082P06LogH4_exact hBridge32
theorem q11EdgeS003G011082P06LogH2_exact : hsum (q11EdgeS003G011082P06LogY ^ 2) 2 4 = q11EdgeS003G011082P06LogH2 := by
  have hBridge1 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt2 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge6 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge8 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogH2 = N3.frac (68212005459286911162744448474953430858541033373773424372429177390688) (341028681535183362713856659046286888493800509808235015236448705782065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P06LogH3 = N3.frac (2110589487340554508665187313022715691729138495) (14772647874780443996629122456279698033240135973) := rfl
  have hInt19 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14772647874780443996629122456279698033240135973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68205736307036672542771331809257377698760101961647003047289741156413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (594066471745583929 : Int) * (2110589487340554508665187313022715691729138495 : Int) * (68205736307036672542771331809257377698760101961647003047289741156413 : Int) = (1253830450047723994623333139210631956186282425284265027887246855 : Int) * 4617028503297373076281 * 14772647874780443996629122456279698033240135973 := rfl
  have hBridge23 : ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH3) = N3.frac (1253830450047723994623333139210631956186282425284265027887246855) (68205736307036672542771331809257377698760101961647003047289741156413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68205736307036672542771331809257377698760101961647003047289741156413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341028681535183362713856659046286888493800509808235015236448705782065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68205736307036672542771331809257377698760101961647003047289741156413 + (1253830450047723994623333139210631956186282425284265027887246855 : Int) * 5) * (341028681535183362713856659046286888493800509808235015236448705782065 : Int) = (68212005459286911162744448474953430858541033373773424372429177390688 : Int) * 5 * 68205736307036672542771331809257377698760101961647003047289741156413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH3)) = N3.frac (68212005459286911162744448474953430858541033373773424372429177390688) (341028681535183362713856659046286888493800509808235015236448705782065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341028681535183362713856659046286888493800509808235015236448705782065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341028681535183362713856659046286888493800509808235015236448705782065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68212005459286911162744448474953430858541033373773424372429177390688 : Int) * 341028681535183362713856659046286888493800509808235015236448705782065 = (68212005459286911162744448474953430858541033373773424372429177390688 : Int) * 341028681535183362713856659046286888493800509808235015236448705782065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH3)) = q11EdgeS003G011082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 2 3 q11EdgeS003G011082P06LogH3 q11EdgeS003G011082P06LogH2 q11EdgeS003G011082P06LogH3_exact hBridge32
theorem q11EdgeS003G011082P06LogH1_exact : hsum (q11EdgeS003G011082P06LogY ^ 2) 1 5 = q11EdgeS003G011082P06LogH1 := by
  have hBridge1 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt2 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge6 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge8 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogH1 = N3.frac (524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907) (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P06LogH2 = N3.frac (68212005459286911162744448474953430858541033373773424372429177390688) (341028681535183362713856659046286888493800509808235015236448705782065) := rfl
  have hInt19 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341028681535183362713856659046286888493800509808235015236448705782065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (594066471745583929 : Int) * (68212005459286911162744448474953430858541033373773424372429177390688 : Int) * (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) = (40522465413889084526246685943349880876369808976591669041052506409299113775235127053152 : Int) * 4617028503297373076281 * 341028681535183362713856659046286888493800509808235015236448705782065 := rfl
  have hBridge23 : ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH2) = N3.frac (40522465413889084526246685943349880876369808976591669041052506409299113775235127053152) (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 + (40522465413889084526246685943349880876369808976591669041052506409299113775235127053152 : Int) * 3) * (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) = (524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907 : Int) * 3 * 1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH2)) = N3.frac (524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907) (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907 : Int) * 1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 = (524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907 : Int) * 1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH2)) = q11EdgeS003G011082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 1 4 q11EdgeS003G011082P06LogH2 q11EdgeS003G011082P06LogH1 q11EdgeS003G011082P06LogH2_exact hBridge32
theorem q11EdgeS003G011082P06LogH0_exact : hsum (q11EdgeS003G011082P06LogY ^ 2) 0 6 = q11EdgeS003G011082P06LogH0 := by
  have hBridge1 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt2 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge6 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge8 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P06LogH0 = N3.frac (7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068) (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P06LogH1 = N3.frac (524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907) (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265) := rfl
  have hInt19 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (594066471745583929 : Int) * (524886903495368599454337768745506399193320027203119661558415692160122188925364815462619907 : Int) * (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) = (311817710824958428510771717605049493391060937539379273969211208914459990479685157048498627436818299894674603 : Int) * 4617028503297373076281 * 1574539143089864131109434566178689147937330972182429209668123918961138669434768741006700265 := rfl
  have hBridge23 : ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH1) = N3.frac (311817710824958428510771717605049493391060937539379273969211208914459990479685157048498627436818299894674603) (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 + (311817710824958428510771717605049493391060937539379273969211208914459990479685157048498627436818299894674603 : Int) * 1) * (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) = (7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068 : Int) * 1 * 7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH1)) = N3.frac (7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068) (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068 : Int) * 7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 = (7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068 : Int) * 7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P06LogY ^ 2) * q11EdgeS003G011082P06LogH1)) = q11EdgeS003G011082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 0 5 q11EdgeS003G011082P06LogH1 q11EdgeS003G011082P06LogH0 q11EdgeS003G011082P06LogH1_exact hBridge32
theorem q11EdgeS003G011082P06LogP0_exact : (q11EdgeS003G011082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P06LogP0 := by
  have hBridge1 : q11EdgeS003G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P06LogP1_exact : (q11EdgeS003G011082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P06LogP1 := by
  have hBridge1 : q11EdgeS003G011082P06LogP1 = N3.frac (594066471745583929) (4617028503297373076281) := rfl
  have hBridge2 : q11EdgeS003G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt4 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge8 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge10 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (594066471745583929 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 1 * 4617028503297373076281 := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogP0 * (q11EdgeS003G011082P06LogY ^ 2)) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594066471745583929 : Int) * 4617028503297373076281 = (594066471745583929 : Int) * 4617028503297373076281 := rfl
  have hBridge19 : (q11EdgeS003G011082P06LogP0 * (q11EdgeS003G011082P06LogY ^ 2)) = q11EdgeS003G011082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 0 q11EdgeS003G011082P06LogP0 q11EdgeS003G011082P06LogP1 q11EdgeS003G011082P06LogP0_exact hBridge19
theorem q11EdgeS003G011082P06LogP2_exact : (q11EdgeS003G011082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P06LogP2 := by
  have hBridge1 : q11EdgeS003G011082P06LogP2 = N3.frac (352914972852246668626584513183077041) (21316952200260380947516771221182825444790961) := rfl
  have hBridge2 : q11EdgeS003G011082P06LogP1 = N3.frac (594066471745583929) (4617028503297373076281) := rfl
  have hBridge3 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt4 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge8 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge10 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge9.trans hBridge8
  have hInt11 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21316952200260380947516771221182825444790961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594066471745583929 : Int) * (594066471745583929 : Int) * (21316952200260380947516771221182825444790961 : Int) = (352914972852246668626584513183077041 : Int) * 4617028503297373076281 * 4617028503297373076281 := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogP1 * (q11EdgeS003G011082P06LogY ^ 2)) = N3.frac (352914972852246668626584513183077041) (21316952200260380947516771221182825444790961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21316952200260380947516771221182825444790961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21316952200260380947516771221182825444790961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352914972852246668626584513183077041 : Int) * 21316952200260380947516771221182825444790961 = (352914972852246668626584513183077041 : Int) * 21316952200260380947516771221182825444790961 := rfl
  have hBridge19 : (q11EdgeS003G011082P06LogP1 * (q11EdgeS003G011082P06LogY ^ 2)) = q11EdgeS003G011082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 1 q11EdgeS003G011082P06LogP1 q11EdgeS003G011082P06LogP2 q11EdgeS003G011082P06LogP1_exact hBridge19
theorem q11EdgeS003G011082P06LogP3_exact : (q11EdgeS003G011082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P06LogP3 := by
  have hBridge1 : q11EdgeS003G011082P06LogP3 = N3.frac (209654952748522714914607886201693469857583187538474089) (98420975912029830509049540850299246318557145687802313199552296041) := rfl
  have hBridge2 : q11EdgeS003G011082P06LogP2 = N3.frac (352914972852246668626584513183077041) (21316952200260380947516771221182825444790961) := rfl
  have hBridge3 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt4 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge8 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge10 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge9.trans hBridge8
  have hInt11 : (21316952200260380947516771221182825444790961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98420975912029830509049540850299246318557145687802313199552296041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (352914972852246668626584513183077041 : Int) * (594066471745583929 : Int) * (98420975912029830509049540850299246318557145687802313199552296041 : Int) = (209654952748522714914607886201693469857583187538474089 : Int) * 21316952200260380947516771221182825444790961 * 4617028503297373076281 := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogP2 * (q11EdgeS003G011082P06LogY ^ 2)) = N3.frac (209654952748522714914607886201693469857583187538474089) (98420975912029830509049540850299246318557145687802313199552296041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98420975912029830509049540850299246318557145687802313199552296041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98420975912029830509049540850299246318557145687802313199552296041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (209654952748522714914607886201693469857583187538474089 : Int) * 98420975912029830509049540850299246318557145687802313199552296041 = (209654952748522714914607886201693469857583187538474089 : Int) * 98420975912029830509049540850299246318557145687802313199552296041 := rfl
  have hBridge19 : (q11EdgeS003G011082P06LogP2 * (q11EdgeS003G011082P06LogY ^ 2)) = q11EdgeS003G011082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 2 q11EdgeS003G011082P06LogP2 q11EdgeS003G011082P06LogP3 q11EdgeS003G011082P06LogP2_exact hBridge19
theorem q11EdgeS003G011082P06LogP4_exact : (q11EdgeS003G011082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P06LogP4 := by
  have hBridge1 : q11EdgeS003G011082P06LogP4 = N3.frac (124548978063302003117213088036389881150682820519972422186449268941315681) (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521) := rfl
  have hBridge2 : q11EdgeS003G011082P06LogP3 = N3.frac (209654952748522714914607886201693469857583187538474089) (98420975912029830509049540850299246318557145687802313199552296041) := rfl
  have hBridge3 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt4 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge8 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge10 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge9.trans hBridge8
  have hInt11 : (98420975912029830509049540850299246318557145687802313199552296041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209654952748522714914607886201693469857583187538474089 : Int) * (594066471745583929 : Int) * (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 : Int) = (124548978063302003117213088036389881150682820519972422186449268941315681 : Int) * 98420975912029830509049540850299246318557145687802313199552296041 * 4617028503297373076281 := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogP3 * (q11EdgeS003G011082P06LogY ^ 2)) = N3.frac (124548978063302003117213088036389881150682820519972422186449268941315681) (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124548978063302003117213088036389881150682820519972422186449268941315681 : Int) * 454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 = (124548978063302003117213088036389881150682820519972422186449268941315681 : Int) * 454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 := rfl
  have hBridge19 : (q11EdgeS003G011082P06LogP3 * (q11EdgeS003G011082P06LogY ^ 2)) = q11EdgeS003G011082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 3 q11EdgeS003G011082P06LogP3 q11EdgeS003G011082P06LogP4 q11EdgeS003G011082P06LogP3_exact hBridge19
theorem q11EdgeS003G011082P06LogP5_exact : (q11EdgeS003G011082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P06LogP5 := by
  have hBridge1 : q11EdgeS003G011082P06LogP5 = N3.frac (73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649) (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401) := rfl
  have hBridge2 : q11EdgeS003G011082P06LogP4 = N3.frac (124548978063302003117213088036389881150682820519972422186449268941315681) (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521) := rfl
  have hBridge3 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt4 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge8 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge10 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge9.trans hBridge8
  have hInt11 : (454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124548978063302003117213088036389881150682820519972422186449268941315681 : Int) * (594066471745583929 : Int) * (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 : Int) = (73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649 : Int) * 454412451108185896424079239878409566504280222852071921982142545154729774728648987303521 * 4617028503297373076281 := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogP4 * (q11EdgeS003G011082P06LogY ^ 2)) = N3.frac (73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649) (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649 : Int) * 2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 = (73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649 : Int) * 2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 := rfl
  have hBridge19 : (q11EdgeS003G011082P06LogP4 * (q11EdgeS003G011082P06LogY ^ 2)) = q11EdgeS003G011082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 4 q11EdgeS003G011082P06LogP4 q11EdgeS003G011082P06LogP5 q11EdgeS003G011082P06LogP4_exact hBridge19
theorem q11EdgeS003G011082P06LogP6_exact : (q11EdgeS003G011082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P06LogP6 := by
  have hBridge1 : q11EdgeS003G011082P06LogP6 = N3.frac (43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921) (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681) := rfl
  have hBridge2 : q11EdgeS003G011082P06LogP5 = N3.frac (73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649) (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401) := rfl
  have hBridge3 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hInt4 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge8 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge10 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge9.trans hBridge8
  have hInt11 : (2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73990371957583952016445296762492437983690024990795540221708882725916929205075566869290649 : Int) * (594066471745583929 : Int) * (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 : Int) = (43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921 : Int) * 2098035239019718248899010373610037303783686645592245481620733251022845870985054409310766050636546350832885401 * 4617028503297373076281 := rfl
  have hBridge15 : (q11EdgeS003G011082P06LogP5 * (q11EdgeS003G011082P06LogY ^ 2)) = N3.frac (43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921) (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921 : Int) * 9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 = (43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921 : Int) * 9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 := rfl
  have hBridge19 : (q11EdgeS003G011082P06LogP5 * (q11EdgeS003G011082P06LogY ^ 2)) = q11EdgeS003G011082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06LogY ^ 2) 5 q11EdgeS003G011082P06LogP5 q11EdgeS003G011082P06LogP6 q11EdgeS003G011082P06LogP5_exact hBridge19
def q11EdgeS003G011082P06LogPositive : QI := ⟨((92147289591 : Rat) / 137438953472), ((368589158365 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P06LogPositive_exact : logPos q11EdgeS003G011082P06LogArgument q11EdgeS003G011082P06LogK = q11EdgeS003G011082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P06LogArgument q11EdgeS003G011082P06LogK q11EdgeS003G011082P06LogDown q11EdgeS003G011082P06LogUp q11EdgeS003G011082P06LogY q11EdgeS003G011082P06LogH0 q11EdgeS003G011082P06LogP6 q11EdgeS003G011082P06LogPositive
    q11EdgeS003G011082P06LogDown_exact q11EdgeS003G011082P06LogUp_exact q11EdgeS003G011082P06LogY_exact q11EdgeS003G011082P06LogH0_exact q11EdgeS003G011082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P06LogDown = N3.frac (33588981291) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G011082P06LogUp = N3.frac (1074847401313) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P06LogY = N3.frac (-770757077) (67948719659) := rfl
  have hBridge7 : q11EdgeS003G011082P06LogH0 = N3.frac (7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068) (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465) := rfl
  have hBridge8 : q11EdgeS003G011082P06LogP6 = N3.frac (43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921) (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (33588981291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33588981290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (67948719659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67948719658 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-770757077 : Int) * 1 < (0 : Int) * 67948719659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770757076 rfl
  have hBridge16 : q11EdgeS003G011082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082P06LogY) = N3.frac (770757077) (67948719659) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-770757077) (67948719659))
  have hInt18 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-770757077 : Int) * (7270003920914148690863581716276384307103865287914669973089809926003075402953693213418852864083069923935842589068 : Int) * (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 : Int) = (-5603406971862328412913390849387829292672045544714874453878370557051716690591185747529452210213745259759402369482163834236 : Int) * 67948719659 * 7269692103203323732435070944558779257610474226977130593815840714794160942963213528261804365455633105635947914465 := rfl
  have hBridge22 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0) = N3.frac (-5603406971862328412913390849387829292672045544714874453878370557051716690591185747529452210213745259759402369482163834236) (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5603406971862328412913390849387829292672045544714874453878370557051716690591185747529452210213745259759402369482163834236 : Int) * (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 : Int) = (-11206813943724656825826781698775658585344091089429748907756741114103433381182371495058904420427490519518804738964327668472 : Int) * 1 * 493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) = N3.frac (-11206813943724656825826781698775658585344091089429748907756741114103433381182371495058904420427490519518804738964327668472) (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (658198081274978290797457755574449793794863627019663093755495927381052630099207708770581106778300540614589580871406323171032822978051280994779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (770757077 : Int) * (43955199211985292292949855704010364770907180448852160812794681264517570249005451502699102013037630524379921 : Int) * (658198081274978290797457755574449793794863627019663093755495927381052630099207708770581106778300540614589580871406323171032822978051280994779 : Int) = (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917 : Int) * 67948719659 * 9686688499476356127369216005943194394559498921605178523198991883760413183081426761259779910024581624686556492742204521234904273681 := rfl
  have hBridge32 : ((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) = N3.frac (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917) (658198081274978290797457755574449793794863627019663093755495927381052630099207708770581106778300540614589580871406323171032822978051280994779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (67948719659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-770757077 : Int) * (-770757077 : Int) * (4617028503297373076281 : Int) = (594066471745583929 : Int) * 67948719659 * 67948719659 := rfl
  have hBridge37 : (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) = N3.frac (594066471745583929) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082P06LogY ^ 2) = (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogY) := pow_two q11EdgeS003G011082P06LogY
  have hBridge39 : (q11EdgeS003G011082P06LogY ^ 2) = N3.frac (594066471745583929) (4617028503297373076281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4617028503297373076281 - (594066471745583929 : Int) * 1) * (4617028503297373076281 : Int) = (4616434436825627492352 : Int) * 1 * 4617028503297373076281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2)) = N3.frac (4616434436825627492352) (4617028503297373076281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (658198081274978290797457755574449793794863627019663093755495927381052630099207708770581106778300540614589580871406323171032822978051280994779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4617028503297373076281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (658113391866720688127108606049634689978548114987722207387324669404807966729741168867467377624627705367266935169057218004120564455859361415168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4616434436825627492352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917 : Int) * 4617028503297373076281 * (658113391866720688127108606049634689978548114987722207387324669404807966729741168867467377624627705367266935169057218004120564455859361415168 : Int) = (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917 : Int) * 658198081274978290797457755574449793794863627019663093755495927381052630099207708770581106778300540614589580871406323171032822978051280994779 * (4616434436825627492352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))) = N3.frac (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917) (658113391866720688127108606049634689978548114987722207387324669404807966729741168867467377624627705367266935169057218004120564455859361415168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (658113391866720688127108606049634689978548114987722207387324669404807966729741168867467377624627705367266935169057218004120564455859361415168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917 : Int) * (329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 : Int) = (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917 : Int) * 1 * 658113391866720688127108606049634689978548114987722207387324669404807966729741168867467377624627705367266935169057218004120564455859361415168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2)))) = N3.frac (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917) (329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G011082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G011082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1074847401313 : Int) * 34359738368 - (33588981291 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS003G011082P06LogUp - q11EdgeS003G011082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074847401312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (33588981291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1074847401312 : Int) = (1 : Int) * 1099511627776 * (33588981291 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082P06LogUp - q11EdgeS003G011082P06LogDown) / q11EdgeS003G011082P06LogDown) = N3.frac (1) (1074847401312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11206813943724656825826781698775658585344091089429748907756741114103433381182371495058904420427490519518804738964327668472 : Int) * 329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 - (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917 : Int) * 493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435) * (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) = (-8622586969484687594440376674515506626946809290680420971638873875840346476906773311658809493282673521861926876219766813333690393536176667730159 : Int) * 493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 * 329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) = N3.frac (-8622586969484687594440376674515506626946809290680420971638873875840346476906773311658809493282673521861926876219766813333690393536176667730159) (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8622586969484687594440376674515506626946809290680420971638873875840346476906773311658809493282673521861926876219766813333690393536176667730159 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520) * (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 : Int) = (24301077444156183961018068587143576223345105609985620610803487245745108010388258939061904184942616850260296847943886256668151149973009490571819556490353567809 : Int) * 380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) + ((q11EdgeS003G011082P06LogK : Rat) * L2.lo)) = N3.frac (24301077444156183961018068587143576223345105609985620610803487245745108010388258939061904184942616850260296847943886256668151149973009490571819556490353567809) (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11206813943724656825826781698775658585344091089429748907756741114103433381182371495058904420427490519518804738964327668472 : Int) * 329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 + (33878780863582487254704658489994805928528193041068839473203572732586226260265603957285617478093699993977045147450917 : Int) * 493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435) * (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) = (-8622586969484687594440298414531711751401250922919309083637178975714421607887590211405797219100012308316785546443392416886704306561886056111889 : Int) * 493966270727808740172252161031600823222638255470913781723424759802946615803534484781617618385847197697216557752707995967435 * 329056695933360344063554303024817344989274057493861103693662334702403983364870584433733688812313852683633467584528609002060282227929680707584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) = N3.frac (-8622586969484687594440298414531711751401250922919309083637178975714421607887590211405797219100012308316785546443392416886704306561886056111889) (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1074847401312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8622586969484687594440298414531711751401250922919309083637178975714421607887590211405797219100012308316785546443392416886704306561886056111889 : Int) * 1074847401312 + (1 : Int) * 380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520) * (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) = (-8622586969131092764756461638401247678351909063207990977956167680424789631142538358187454323542469412826015209216260479257108290208913855110929 : Int) * 380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 * 1074847401312 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) + ((q11EdgeS003G011082P06LogUp - q11EdgeS003G011082P06LogDown) / q11EdgeS003G011082P06LogDown)) = N3.frac (-8622586969131092764756461638401247678351909063207990977956167680424789631142538358187454323542469412826015209216260479257108290208913855110929) (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8622586969131092764756461638401247678351909063207990977956167680424789631142538358187454323542469412826015209216260479257108290208913855110929 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520) * (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 : Int) = (24301077444189905391802673186134711834496639256327525635059746947647589701799316883364714069064190263542393145931035384049111496041143164813515878547434674111 : Int) * 380060483803031197393405219993664033462611536405409574766179996581276600786425525020962410578222499849596655060130543397379625973258781217259520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) + ((q11EdgeS003G011082P06LogUp - q11EdgeS003G011082P06LogDown) / q11EdgeS003G011082P06LogDown)) + ((q11EdgeS003G011082P06LogK : Rat) * L2.hi)) = N3.frac (24301077444189905391802673186134711834496639256327525635059746947647589701799316883364714069064190263542393145931035384049111496041143164813515878547434674111) (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (737178316728 : Int) * 36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 ≤ (24301077444156183961018068587143576223345105609985620610803487245745108010388258939061904184942616850260296847943886256668151149973009490571819556490353567809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8844741736928927244630303873106963001789917799645451272591373828111482785715838070957606118990390613940091245486581016850771236381275734859036983442783862784 rfl
  have hInt115 : (24301077444156183961018068587143576223345105609985620610803487245745108010388258939061904184942616850260296847943886256668151149973009490571819556490353567809 : Int) * 1099511627776 < ((737178316728 : Int)+1) * 36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27400650471459515499949509129828831205078400415286949885377146964017709641578466301921652091975958019787617099939076579487465188375611817140963016557216137215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) + ((q11EdgeS003G011082P06LogK : Rat) * L2.lo))) = N3.frac (737178316728) 1099511627776 := root129_rdn_cert (737178316728 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((737178316730 : Int)-1) * 36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 < (24301077444189905391802673186134711834496639256327525635059746947647589701799316883364714069064190263542393145931035384049111496041143164813515878547434674111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9676454781456803977329734082154506083142300645505918710813021573392329025060374839251467424106121257646272276358605195994472379471633699312616960809695707135 rfl
  have hInt119 : (24301077444189905391802673186134711834496639256327525635059746947647589701799316883364714069064190263542393145931035384049111496041143164813515878547434674111 : Int) * 1099511627776 ≤ (737178316730 : Int) * 36245392208388442744579813002935794206868318214932401157968520792129192427294304372879258210966348633727708345425657596338236424756887552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26568937426931638767250078920781288123726017569426482447155499218736863402233929533627790786860227376081436069067052400343764045285253852687383039190304292864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) + ((q11EdgeS003G011082P06LogUp - q11EdgeS003G011082P06LogDown) / q11EdgeS003G011082P06LogDown)) + ((q11EdgeS003G011082P06LogK : Rat) * L2.hi))) = N3.frac (737178316730) 1099511627776 := root129_rup_cert (737178316730 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082P06LogPositive.lo = N3.frac (92147289591) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G011082P06LogPositive.hi = N3.frac (368589158365) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (737178316728 : Int) * 137438953472 = (92147289591 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) + ((q11EdgeS003G011082P06LogK : Rat) * L2.lo))) = q11EdgeS003G011082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (737178316730 : Int) * 549755813888 = (368589158365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082P06LogY * q11EdgeS003G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P06LogY) * q11EdgeS003G011082P06LogP6) / ((1 : Rat) - (q11EdgeS003G011082P06LogY ^ 2))))) + ((q11EdgeS003G011082P06LogUp - q11EdgeS003G011082P06LogDown) / q11EdgeS003G011082P06LogDown)) + ((q11EdgeS003G011082P06LogK : Rat) * L2.hi))) = q11EdgeS003G011082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082P06LogValue : QI := ⟨((92147289591 : Rat) / 137438953472), ((368589158365 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P06LogValue_exact : logI q11EdgeS003G011082P06LogArgument = q11EdgeS003G011082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P06LogArgument q11EdgeS003G011082P06LogK q11EdgeS003G011082P06LogPositive q11EdgeS003G011082P06LogValue q11EdgeS003G011082P06LogK_exact q11EdgeS003G011082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P06LogArgument = N3.frac (763766598051566632166804993468597644321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (763766598051566632166804993468597644321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763766598051566632166804993468597644320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P06LogPositive.lo = N3.frac (92147289591) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G011082P06LogPositive.hi = N3.frac (368589158365) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G011082P06LogValue.lo = N3.frac (92147289591) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G011082P06LogValue.hi = N3.frac (368589158365) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (92147289591 : Int) * 137438953472 = (92147289591 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G011082P06LogPositive.lo = q11EdgeS003G011082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (368589158365 : Int) * 549755813888 = (368589158365 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G011082P06LogPositive.hi = q11EdgeS003G011082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P06AtanMagnitude : Rat := ((27200151325216937361 : Rat) / 4890640646875000000)
def q11EdgeS003G011082P06AtanReduced : Rat := ((4890640646875000000 : Rat) / 27200151325216937361)
def q11EdgeS003G011082P06AtanRatio : Rat := ((-7637588737716937361 : Rat) / 113691245947742749444)
def q11EdgeS003G011082P06AtanDown : Rat := ((-73863361733 : Rat) / 1099511627776)
def q11EdgeS003G011082P06AtanUp : Rat := ((-18465840433 : Rat) / 274877906944)
def q11EdgeS003G011082P06AtanIndex : Nat := 1
theorem q11EdgeS003G011082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P06AtanArgument = q11EdgeS003G011082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P06AtanArgument = N3.frac (27200151325216937361) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (27200151325216937361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27200151325216937361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P06AtanMagnitude = N3.frac (27200151325216937361) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27200151325216937361 : Int) * 4890640646875000000 = (27200151325216937361 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082P06AtanArgument = q11EdgeS003G011082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P06AtanMagnitude = q11EdgeS003G011082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P06AtanMagnitude = N3.frac (27200151325216937361) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (27200151325216937361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22309510678341937360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (27200151325216937361 : Int) = (4890640646875000000 : Int) * 1 * (27200151325216937361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P06AtanMagnitude) = N3.frac (4890640646875000000) (27200151325216937361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P06AtanReduced = N3.frac (4890640646875000000) (27200151325216937361) := rfl
  have hInt14 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 27200151325216937361 = (4890640646875000000 : Int) * 27200151325216937361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P06AtanMagnitude) = q11EdgeS003G011082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P06AtanIndex_exact : atIdx q11EdgeS003G011082P06AtanReduced = q11EdgeS003G011082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P06AtanReduced = N3.frac (4890640646875000000) (27200151325216937361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27200151325216937361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27200151325216937360 rfl
  have hInt12 : (1 : Int) * 27200151325216937361 ≤ (4890640646875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11924973849783062639 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27200151325216937361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27200151325216937360 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4890640646875000000 : Int) * 8 < (3 : Int) * 27200151325216937361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42475328800650812082 rfl
  have hBridge25 : q11EdgeS003G011082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G011082P06AtanIndex]
theorem q11EdgeS003G011082P06AtanRatio_exact : (q11EdgeS003G011082P06AtanReduced - (q11EdgeS003G011082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P06AtanReduced * ((q11EdgeS003G011082P06AtanIndex : Rat) / 4)) = q11EdgeS003G011082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P06AtanReduced = N3.frac (4890640646875000000) (27200151325216937361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G011082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G011082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108800605300867749444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 4 - (1 : Int) * 27200151325216937361) * (108800605300867749444 : Int) = (-7637588737716937361 : Int) * 27200151325216937361 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082P06AtanReduced - ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7637588737716937361) (108800605300867749444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (1 : Int) * (27200151325216937361 : Int) = (1222660161718750000 : Int) * 27200151325216937361 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082P06AtanReduced * ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1222660161718750000) (27200151325216937361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27200151325216937361 + (1222660161718750000 : Int) * 1) * (27200151325216937361 : Int) = (28422811486935687361 : Int) * 1 * 27200151325216937361 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P06AtanReduced * ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28422811486935687361) (27200151325216937361) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (108800605300867749444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27200151325216937361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113691245947742749444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28422811486935687361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7637588737716937361 : Int) * 27200151325216937361 * (113691245947742749444 : Int) = (-7637588737716937361 : Int) * 108800605300867749444 * (28422811486935687361 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P06AtanReduced - ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P06AtanReduced * ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7637588737716937361) (113691245947742749444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P06AtanRatio = N3.frac (-7637588737716937361) (113691245947742749444) := rfl
  have hInt35 : (113691245947742749444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (113691245947742749444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7637588737716937361 : Int) * 113691245947742749444 = (-7637588737716937361 : Int) * 113691245947742749444 := rfl
  have hBridge38 : ((q11EdgeS003G011082P06AtanReduced - ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P06AtanReduced * ((q11EdgeS003G011082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P06AtanDown_exact : rdn q11EdgeS003G011082P06AtanRatio = q11EdgeS003G011082P06AtanDown := by
  have hBridge1 : q11EdgeS003G011082P06AtanRatio = N3.frac (-7637588737716937361) (113691245947742749444) := rfl
  have hInt2 : 0 < (113691245947742749444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73863361733 : Int) * 113691245947742749444 ≤ (-7637588737716937361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22798193291616887316 rfl
  have hInt4 : (-7637588737716937361 : Int) * 1099511627776 < ((-73863361733 : Int)+1) * 113691245947742749444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90893052656125862127 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P06AtanRatio) = N3.frac (-73863361733) 1099511627776 := root129_rdn_cert (-73863361733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73863361733 : Int) * 1099511627776 = (-73863361733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P06AtanRatio) = q11EdgeS003G011082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P06AtanUp_exact : rup q11EdgeS003G011082P06AtanRatio = q11EdgeS003G011082P06AtanUp := by
  have hBridge1 : q11EdgeS003G011082P06AtanRatio = N3.frac (-7637588737716937361) (113691245947742749444) := rfl
  have hInt2 : 0 < (113691245947742749444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73863361732 : Int)-1) * 113691245947742749444 < (-7637588737716937361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22798193291616887315 rfl
  have hInt4 : (-7637588737716937361 : Int) * 1099511627776 ≤ (-73863361732 : Int) * 113691245947742749444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90893052656125862128 rfl
  have hBridge5 : (rup q11EdgeS003G011082P06AtanRatio) = N3.frac (-73863361732) 1099511627776 := root129_rup_cert (-73863361732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P06AtanUp = N3.frac (-18465840433) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73863361732 : Int) * 274877906944 = (-18465840433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P06AtanRatio) = q11EdgeS003G011082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P06AtanH0 : Rat := ((1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G011082P06AtanH1 : Rat := ((351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G011082P06AtanH2 : Rat := ((174355979930716869589475448358327777167235878801273592823305574976535425259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G011082P06AtanH3 : Rat := ((144182672062285248679217106911558106181845371187919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G011082P06AtanH4 : Rat := ((13249081849902420842898335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G011082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P06AtanP1 : Rat := ((5455796206500008763289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G011082P06AtanP2 : Rat := ((29765712246859886263687765326433795234097521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G011082P06AtanP3 : Rat := ((162395659960189019859987878840945570037680354241541089719230706569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G011082P06AtanP4 : Rat := ((885997625562864618695175607381288117697875318921639571937888879997839415046039338345441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G011082P06AtanP5 : Rat := ((4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G011082P06AtanP6 : Rat := ((26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G011082P06AtanH6_exact : hsum (-q11EdgeS003G011082P06AtanDown ^ 2) 6 0 = q11EdgeS003G011082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge8 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (-5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P06AtanH5_exact : hsum (-q11EdgeS003G011082P06AtanDown ^ 2) 5 1 = q11EdgeS003G011082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge8 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (-5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5455796206500008763289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH6)) = q11EdgeS003G011082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P06AtanDown ^ 2) 5 0 q11EdgeS003G011082P06AtanH6 q11EdgeS003G011082P06AtanH5 q11EdgeS003G011082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe5938cd0961257a : q11EdgeS003G011082P06AtanH4 = N3.frac (13249081849902420842898335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanH4_exact : hsum (-q11EdgeS003G011082P06AtanDown ^ 2) 4 2 = q11EdgeS003G011082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge8 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (-5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P06AtanH4 = N3.frac (13249081849902420842898335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe5938cd0961257a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5455796206500008763289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5455796206500008763289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH5) = N3.frac (-5455796206500008763289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5455796206500008763289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249081849902420842898335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH5)) = N3.frac (13249081849902420842898335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249081849902420842898335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249081849902420842898335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH5)) = q11EdgeS003G011082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P06AtanDown ^ 2) 4 1 q11EdgeS003G011082P06AtanH5 q11EdgeS003G011082P06AtanH4 q11EdgeS003G011082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c50ed2bbc6ef1d62 : q11EdgeS003G011082P06AtanH3 = N3.frac (144182672062285248679217106911558106181845371187919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanH3_exact : hsum (-q11EdgeS003G011082P06AtanDown ^ 2) 3 3 = q11EdgeS003G011082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge8 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (-5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P06AtanH3 = N3.frac (144182672062285248679217106911558106181845371187919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c50ed2bbc6ef1d62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P06AtanH4 = N3.frac (13249081849902420842898335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe5938cd0961257a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5455796206500008763289 : Int) * (13249081849902420842898335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-72284290496305746135384503907701823441707223815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH4) = N3.frac (-72284290496305746135384503907701823441707223815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-72284290496305746135384503907701823441707223815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144182672062285248679217106911558106181845371187919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH4)) = N3.frac (144182672062285248679217106911558106181845371187919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144182672062285248679217106911558106181845371187919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144182672062285248679217106911558106181845371187919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH4)) = q11EdgeS003G011082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P06AtanDown ^ 2) 3 2 q11EdgeS003G011082P06AtanH4 q11EdgeS003G011082P06AtanH3 q11EdgeS003G011082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6fe96f7ad3842195 : q11EdgeS003G011082P06AtanH2 = N3.frac (174355979930716869589475448358327777167235878801273592823305574976535425259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanH2_exact : hsum (-q11EdgeS003G011082P06AtanDown ^ 2) 2 4 = q11EdgeS003G011082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge8 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (-5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P06AtanH2 = N3.frac (174355979930716869589475448358327777167235878801273592823305574976535425259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fe96f7ad3842195
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P06AtanH3 = N3.frac (144182672062285248679217106911558106181845371187919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c50ed2bbc6ef1d62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5455796206500008763289 : Int) * (144182672062285248679217106911558106181845371187919 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-112375896468635807854200843044231179937005397882536806146687790286786513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH3) = N3.frac (-112375896468635807854200843044231179937005397882536806146687790286786513) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-112375896468635807854200843044231179937005397882536806146687790286786513 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174355979930716869589475448358327777167235878801273592823305574976535425259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH3)) = N3.frac (174355979930716869589475448358327777167235878801273592823305574976535425259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174355979930716869589475448358327777167235878801273592823305574976535425259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174355979930716869589475448358327777167235878801273592823305574976535425259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH3)) = q11EdgeS003G011082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P06AtanDown ^ 2) 2 3 q11EdgeS003G011082P06AtanH3 q11EdgeS003G011082P06AtanH2 q11EdgeS003G011082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb889871f1d33ddc : q11EdgeS003G011082P06AtanH1 = N3.frac (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanH1_exact : hsum (-q11EdgeS003G011082P06AtanDown ^ 2) 1 5 = q11EdgeS003G011082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge8 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (-5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P06AtanH1 = N3.frac (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb889871f1d33ddc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P06AtanH2 = N3.frac (174355979930716869589475448358327777167235878801273592823305574976535425259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fe96f7ad3842195
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5455796206500008763289 : Int) * (174355979930716869589475448358327777167235878801273592823305574976535425259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-951250693886596757863656374550156727237295192256550279183353285281345278593605310531650282516851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH2) = N3.frac (-951250693886596757863656374550156727237295192256550279183353285281345278593605310531650282516851) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-951250693886596757863656374550156727237295192256550279183353285281345278593605310531650282516851 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH2)) = N3.frac (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH2)) = q11EdgeS003G011082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P06AtanDown ^ 2) 1 4 q11EdgeS003G011082P06AtanH2 q11EdgeS003G011082P06AtanH1 q11EdgeS003G011082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e1d07c881490ecc : q11EdgeS003G011082P06AtanH0 = N3.frac (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanH0_exact : hsum (-q11EdgeS003G011082P06AtanDown ^ 2) 0 6 = q11EdgeS003G011082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge8 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (-5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P06AtanH0 = N3.frac (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e1d07c881490ecc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P06AtanH1 = N3.frac (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb889871f1d33ddc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5455796206500008763289 : Int) * (351486610233063566837314925143425942182208950996591156762078512005384909475212085443257094062018189 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1917639314745095369003127073936726289978056971845527867481690738820465247085449394701793894909613543235216594149313463621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH1) = N3.frac (-1917639314745095369003127073936726289978056971845527867481690738820465247085449394701793894909613543235216594149313463621) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1917639314745095369003127073936726289978056971845527867481690738820465247085449394701793894909613543235216594149313463621 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH1)) = N3.frac (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P06AtanDown ^ 2)) * q11EdgeS003G011082P06AtanH1)) = q11EdgeS003G011082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P06AtanDown ^ 2) 0 5 q11EdgeS003G011082P06AtanH1 q11EdgeS003G011082P06AtanH0 q11EdgeS003G011082P06AtanH1_exact hBridge33
theorem q11EdgeS003G011082P06AtanP0_exact : (q11EdgeS003G011082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95216a55e9c012e9 : q11EdgeS003G011082P06AtanP1 = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanP1_exact : (q11EdgeS003G011082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P06AtanP1 = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95216a55e9c012e9
  have hBridge2 : q11EdgeS003G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge10 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5455796206500008763289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06AtanP0 * (q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5455796206500008763289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5455796206500008763289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P06AtanP0 * (q11EdgeS003G011082P06AtanDown ^ 2)) = q11EdgeS003G011082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06AtanDown ^ 2) 0 q11EdgeS003G011082P06AtanP0 q11EdgeS003G011082P06AtanP1 q11EdgeS003G011082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_61c514b7b1cba1e1 : q11EdgeS003G011082P06AtanP2 = N3.frac (29765712246859886263687765326433795234097521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanP2_exact : (q11EdgeS003G011082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P06AtanP2 = N3.frac (29765712246859886263687765326433795234097521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61c514b7b1cba1e1
  have hBridge2 : q11EdgeS003G011082P06AtanP1 = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95216a55e9c012e9
  have hBridge3 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge10 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5455796206500008763289 : Int) * (5455796206500008763289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (29765712246859886263687765326433795234097521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06AtanP1 * (q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (29765712246859886263687765326433795234097521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29765712246859886263687765326433795234097521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (29765712246859886263687765326433795234097521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P06AtanP1 * (q11EdgeS003G011082P06AtanDown ^ 2)) = q11EdgeS003G011082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06AtanDown ^ 2) 1 q11EdgeS003G011082P06AtanP1 q11EdgeS003G011082P06AtanP2 q11EdgeS003G011082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fdc8db987ecf1bee : q11EdgeS003G011082P06AtanP3 = N3.frac (162395659960189019859987878840945570037680354241541089719230706569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanP3_exact : (q11EdgeS003G011082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P06AtanP3 = N3.frac (162395659960189019859987878840945570037680354241541089719230706569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdc8db987ecf1bee
  have hBridge2 : q11EdgeS003G011082P06AtanP2 = N3.frac (29765712246859886263687765326433795234097521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61c514b7b1cba1e1
  have hBridge3 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge10 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29765712246859886263687765326433795234097521 : Int) * (5455796206500008763289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (162395659960189019859987878840945570037680354241541089719230706569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06AtanP2 * (q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (162395659960189019859987878840945570037680354241541089719230706569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162395659960189019859987878840945570037680354241541089719230706569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (162395659960189019859987878840945570037680354241541089719230706569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P06AtanP2 * (q11EdgeS003G011082P06AtanDown ^ 2)) = q11EdgeS003G011082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06AtanDown ^ 2) 2 q11EdgeS003G011082P06AtanP2 q11EdgeS003G011082P06AtanP3 q11EdgeS003G011082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4329a07c1124ad11 : q11EdgeS003G011082P06AtanP4 = N3.frac (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanP4_exact : (q11EdgeS003G011082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P06AtanP4 = N3.frac (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4329a07c1124ad11
  have hBridge2 : q11EdgeS003G011082P06AtanP3 = N3.frac (162395659960189019859987878840945570037680354241541089719230706569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fdc8db987ecf1bee
  have hBridge3 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge10 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162395659960189019859987878840945570037680354241541089719230706569 : Int) * (5455796206500008763289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06AtanP3 * (q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P06AtanP3 * (q11EdgeS003G011082P06AtanDown ^ 2)) = q11EdgeS003G011082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06AtanDown ^ 2) 3 q11EdgeS003G011082P06AtanP3 q11EdgeS003G011082P06AtanP4 q11EdgeS003G011082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_beec4983a43d2728 : q11EdgeS003G011082P06AtanP5 = N3.frac (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanP5_exact : (q11EdgeS003G011082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P06AtanP5 = N3.frac (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_beec4983a43d2728
  have hBridge2 : q11EdgeS003G011082P06AtanP4 = N3.frac (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4329a07c1124ad11
  have hBridge3 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge10 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (885997625562864618695175607381288117697875318921639571937888879997839415046039338345441 : Int) * (5455796206500008763289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06AtanP4 * (q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P06AtanP4 * (q11EdgeS003G011082P06AtanDown ^ 2)) = q11EdgeS003G011082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06AtanDown ^ 2) 4 q11EdgeS003G011082P06AtanP4 q11EdgeS003G011082P06AtanP5 q11EdgeS003G011082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a75c43c3684684e5 : q11EdgeS003G011082P06AtanP6 = N3.frac (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanP6_exact : (q11EdgeS003G011082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P06AtanP6 = N3.frac (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a75c43c3684684e5
  have hBridge2 : q11EdgeS003G011082P06AtanP5 = N3.frac (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_beec4983a43d2728
  have hBridge3 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73863361733 : Int) * (-73863361733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5455796206500008763289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P06AtanDown ^ 2) = (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanDown) := pow_two q11EdgeS003G011082P06AtanDown
  have hBridge10 : (q11EdgeS003G011082P06AtanDown ^ 2) = N3.frac (5455796206500008763289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4833822484513891978203454179772486612246346910843626499835123682606668736814665752380996633760593789881315449 : Int) * (5455796206500008763289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P06AtanP5 * (q11EdgeS003G011082P06AtanDown ^ 2)) = N3.frac (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P06AtanP5 * (q11EdgeS003G011082P06AtanDown ^ 2)) = q11EdgeS003G011082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P06AtanDown ^ 2) 5 q11EdgeS003G011082P06AtanP5 q11EdgeS003G011082P06AtanP6 q11EdgeS003G011082P06AtanP5_exact hBridge19
def q11EdgeS003G011082P06AtanSeries : QI := ⟨((-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331 : Rat) / (6435 * 2 ^ 520)), ((-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G011082P06AtanShifted : QI := ⟨((374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557 : Rat) / (613689422607421875 * 2 ^ 520)), ((374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G011082P06AtanPositive : QI := ⟨((2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G011082P06AtanValue : QI := ⟨((765752242891 : Rat) / 549755813888), ((191438060723 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2ccf695c95b40a50 : q11EdgeS003G011082P06AtanSeries.lo = N3.frac (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71aa69defff38a62 : q11EdgeS003G011082P06AtanSeries.hi = N3.frac (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanSeries_exact : atser q11EdgeS003G011082P06AtanRatio = q11EdgeS003G011082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P06AtanRatio q11EdgeS003G011082P06AtanDown q11EdgeS003G011082P06AtanUp q11EdgeS003G011082P06AtanH0 q11EdgeS003G011082P06AtanP6 q11EdgeS003G011082P06AtanSeries
    q11EdgeS003G011082P06AtanDown_exact q11EdgeS003G011082P06AtanUp_exact q11EdgeS003G011082P06AtanH0_exact q11EdgeS003G011082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P06AtanDown = N3.frac (-73863361733) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082P06AtanUp = N3.frac (-18465840433) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G011082P06AtanH0 = N3.frac (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e1d07c881490ecc
  have hBridge7 : q11EdgeS003G011082P06AtanP6 = N3.frac (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a75c43c3684684e5
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-73863361733 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73863361732 rfl
  have hBridge11 : q11EdgeS003G011082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-73863361733 : Int) * (1276296050338274656510676863067554151503226310478620110983694690748800107651250941946972655978758613017536853532360695757499 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-94271516844535157968954448713432460308048690687445285620277247407610190987153689334986224592818812597603687285119396892167707084385767 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanH0) = N3.frac (-94271516844535157968954448713432460308048690687445285620277247407610190987153689334986224592818812597603687285119396892167707084385767) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082P06AtanDown) = N3.frac (73863361733) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73863361733) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73863361733 : Int) * (26372350373905339211416592492459221270735431523918082918180514642956599439556781731917177749015743945133548583124236553742979751761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1947950455417187874072932734628767535471819105591012800045455595264806645023567638257924731672008579731503803989235103848579008513617286761813 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082P06AtanDown) * q11EdgeS003G011082P06AtanP6) = N3.frac (1947950455417187874072932734628767535471819105591012800045455595264806645023567638257924731672008579731503803989235103848579008513617286761813) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1947950455417187874072932734628767535471819105591012800045455595264806645023567638257924731672008579731503803989235103848579008513617286761813 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1947950455417187874072932734628767535471819105591012800045455595264806645023567638257924731672008579731503803989235103848579008513617286761813 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082P06AtanDown) * q11EdgeS003G011082P06AtanP6) / (13 : Rat)) = N3.frac (1947950455417187874072932734628767535471819105591012800045455595264806645023567638257924731672008579731503803989235103848579008513617286761813) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-94271516844535157968954448713432460308048690687445285620277247407610190987153689334986224592818812597603687285119396892167707084385767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1947950455417187874072932734628767535471819105591012800045455595264806645023567638257924731672008579731503803989235103848579008513617286761813 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanH0) - (((-q11EdgeS003G011082P06AtanDown) * q11EdgeS003G011082P06AtanP6) / (13 : Rat))) = N3.frac (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-94271516844535157968954448713432460308048690687445285620277247407610190987153689334986224592818812597603687285119396892167707084385767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1947950455417187874072932734628767535471819105591012800045455595264806645023567638257924731672008579731503803989235103848579008513617286761813 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1481574519978720855303316975854658020039709705877185219813450002186175853297199824631447605216980252478327326842926891618389770350164587452981169585108651063461 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanH0) + (((-q11EdgeS003G011082P06AtanDown) * q11EdgeS003G011082P06AtanP6) / (13 : Rat))) = N3.frac (-1481574519978720855303316975854658020039709705877185219813450002186175853297199824631447605216980252478327326842926891618389770350164587452981169585108651063461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18465840433 : Int) * 1099511627776 - (-73863361733 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G011082P06AtanUp - q11EdgeS003G011082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1481574519978720855303316975854658020039709705877185219813450002186175853297199824631447605216980252478327326842926891618389770350164587452981169585108651063461 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanH0) + (((-q11EdgeS003G011082P06AtanDown) * q11EdgeS003G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P06AtanUp - q11EdgeS003G011082P06AtanDown)) = N3.frac (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082P06AtanSeries.lo = N3.frac (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ccf695c95b40a50
  have hBridge53 : q11EdgeS003G011082P06AtanSeries.hi = N3.frac (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71aa69defff38a62
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanH0) - (((-q11EdgeS003G011082P06AtanDown) * q11EdgeS003G011082P06AtanP6) / (13 : Rat))) = q11EdgeS003G011082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082P06AtanDown * q11EdgeS003G011082P06AtanH0) + (((-q11EdgeS003G011082P06AtanDown) * q11EdgeS003G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P06AtanUp - q11EdgeS003G011082P06AtanDown)) = q11EdgeS003G011082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aab2999b094e3fdd : q11EdgeS003G011082P06AtanShifted.lo = N3.frac (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d7c98bc318b0a91 : q11EdgeS003G011082P06AtanShifted.hi = N3.frac (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanShifted_exact : atanS q11EdgeS003G011082P06AtanReduced = q11EdgeS003G011082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P06AtanReduced q11EdgeS003G011082P06AtanRatio q11EdgeS003G011082P06AtanIndex q11EdgeS003G011082P06AtanSeries q11EdgeS003G011082P06AtanShifted
    q11EdgeS003G011082P06AtanIndex_exact q11EdgeS003G011082P06AtanRatio_exact q11EdgeS003G011082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082P06AtanSeries.lo = N3.frac (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ccf695c95b40a50
  have hBridge9 : q11EdgeS003G011082P06AtanSeries.hi = N3.frac (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71aa69defff38a62
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1481574519978722783774267838870653352243116988357045336914364537288847898298239136790026178548942127823811682131420825807155719692917397546199598066222545258331 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G011082P06AtanSeries.lo) = N3.frac (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1481574519958632403382033565845717441865990680699692990765400912830397178262010557492142413451506082705113756008513405316623518731832379729484949469162673780901 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G011082P06AtanSeries.hi) = N3.frac (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082P06AtanShifted.lo = N3.frac (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aab2999b094e3fdd
  have hBridge21 : q11EdgeS003G011082P06AtanShifted.hi = N3.frac (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d7c98bc318b0a91
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G011082P06AtanSeries.lo) = q11EdgeS003G011082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G011082P06AtanSeries.hi) = q11EdgeS003G011082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e5a913b059644c7b : q11EdgeS003G011082P06AtanPositive.lo = N3.frac (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91ad724b32289c7e : q11EdgeS003G011082P06AtanPositive.hi = N3.frac (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P06AtanPositive_exact : atanP q11EdgeS003G011082P06AtanMagnitude = q11EdgeS003G011082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P06AtanMagnitude q11EdgeS003G011082P06AtanReduced q11EdgeS003G011082P06AtanShifted q11EdgeS003G011082P06AtanPositive
    q11EdgeS003G011082P06AtanReduced_exact q11EdgeS003G011082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P06AtanMagnitude = N3.frac (27200151325216937361) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (27200151325216937361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22309510678341937360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P06AtanShifted.lo = N3.frac (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aab2999b094e3fdd
  have hBridge24 : q11EdgeS003G011082P06AtanShifted.hi = N3.frac (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d7c98bc318b0a91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (374735678449139035311488767495510539041621465803449623612777038110198449979563181912452935870245652002740486361943383900122657654712357514027443024237585166030749440990362219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P06AtanShifted.hi) = N3.frac (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (374735678447223067328585358875832386586002145954488641146833468868209992266847846862085319647616108525290440069584615384363084412058587340174185979460854811686961878424241557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P06AtanShifted.lo) = N3.frac (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P06AtanPositive.lo = N3.frac (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a913b059644c7b
  have hBridge46 : q11EdgeS003G011082P06AtanPositive.hi = N3.frac (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91ad724b32289c7e
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P06AtanShifted.hi) = q11EdgeS003G011082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P06AtanShifted.lo) = q11EdgeS003G011082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P06AtanValue_exact : atanI q11EdgeS003G011082P06AtanArgument = q11EdgeS003G011082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P06AtanArgument q11EdgeS003G011082P06AtanMagnitude q11EdgeS003G011082P06AtanPositive q11EdgeS003G011082P06AtanValue
    q11EdgeS003G011082P06AtanMagnitude_exact q11EdgeS003G011082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P06AtanArgument = N3.frac (27200151325216937361) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (27200151325216937361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27200151325216937361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P06AtanPositive.lo = N3.frac (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a913b059644c7b
  have hBridge10 : q11EdgeS003G011082P06AtanPositive.hi = N3.frac (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91ad724b32289c7e
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1531504485782 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104555931705689191256801151415039736472493812593289989915227411607357218724617872419285708240034381146161847396162436775346131125068777347078101283834326410422456737842855936 rfl
  have hInt13 : (2934031889902360526113221036485260669091154650472539884656906151414461143475394197031633628086881112495356203066321343872767230268106513258415952972707406854467096235030496661 : Int) * 1099511627776 < ((1531504485782 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2001870924475478102096686418493520317978915344035422202117270583762504879261790203648098596171684943980433733839922468919085173462208473082738806219929129589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P06AtanPositive.lo) = N3.frac (1531504485782) 1099511627776 := root129_rdn_cert (1531504485782 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1531504485784 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104758162753552155058695782563095766129878254136986481409958416550219778788004389140584937948389730688924493813561840136939088421722771205905631571145923716188161206206332927 rfl
  have hInt17 : (2934031889904276494106656579385844658013541408171043667395106766439593162148272022058850554799442696353143170880738709014159781416940707960741366540420523460959968335115434603 : Int) * 1099511627776 ≤ (1531504485784 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2001668693427615138294791787345464288321530902491725710622539578819642319198403686926799366463329594437671087422523065557492216165554479223911275932617532283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G011082P06AtanPositive.hi) = N3.frac (1531504485784) 1099511627776 := root129_rup_cert (1531504485784 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P06AtanValue.lo = N3.frac (765752242891) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G011082P06AtanValue.hi = N3.frac (191438060723) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1531504485782 : Int) * 549755813888 = (765752242891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P06AtanPositive.lo) = q11EdgeS003G011082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1531504485784 : Int) * 137438953472 = (191438060723 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P06AtanPositive.hi) = q11EdgeS003G011082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P06 : EV := ⟨⟨((-156732933417 : Rat) / 274877906944), ((-626931733665 : Rat) / 1099511627776)⟩, ⟨((92147289591 : Rat) / 274877906944), ((368589158365 : Rat) / 1099511627776)⟩, ⟨((765752242891 : Rat) / 549755813888), ((191438060723 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G011082P06AtU_exact : edge q11EdgeS003G011082P06U q11EdgeS003G011082Y = q11EdgeS003G011082P06 := by
  refine q11Edge082_exact q11EdgeS003G011082P06U q11EdgeS003G011082Y q11EdgeS003G011082P06LogArgument q11EdgeS003G011082P06AtanArgument q11EdgeS003G011082P06LogValue q11EdgeS003G011082P06AtanValue q11EdgeS003G011082P06
    q11EdgeS003G011082P06LogArgument_exact q11EdgeS003G011082P06AtanArgument_exact q11EdgeS003G011082P06LogValue_exact q11EdgeS003G011082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P06U = N3.frac (27200151325216937361) (19764773452254445000) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (19764773452254445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19764773452254444999 rfl
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (27200151325216937361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27200151325216937361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P06LogValue.lo = N3.frac (92147289591) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G011082P06LogValue.hi = N3.frac (368589158365) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (92147289591 : Int) * (274877906944 : Int) = (92147289591 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.lo) = N3.frac (92147289591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (368589158365 : Int) * (1099511627776 : Int) = (368589158365 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.hi) = N3.frac (368589158365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P06AtanValue.lo = N3.frac (765752242891) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G011082P06AtanValue.hi = N3.frac (191438060723) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((92147289591 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182730617353 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.lo) - (1 : Rat)) = N3.frac (-182730617353) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27200151325216937361 : Int) * (-182730617353 : Int) * (5432899557778038959720366080000 : Int) = (-4970300443751912040627460625433 : Int) * 19764773452254445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4970300443751912040627460625433) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (765752242891 : Int) * (271644977888901947986018304 : Int) = (93625476112960559002890625 : Int) * 3952954690450889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.lo) = N3.frac (93625476112960559002890625) (271644977888901947986018304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4970300443751912040627460625433 : Int) * 271644977888901947986018304 + (93625476112960559002890625 : Int) * 5432899557778038959720366080000) * (5432899557778038959720366080000 : Int) = (-3097790921492700860569648125433 : Int) * 5432899557778038959720366080000 * 271644977888901947986018304 := rfl
  have hBridge57 : ((q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.lo)) = N3.frac (-3097790921492700860569648125433) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((368589158365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-730922469411 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.hi) - (1 : Rat)) = N3.frac (-730922469411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27200151325216937361 : Int) * (-730922469411 : Int) * (21731598231112155838881464320000 : Int) = (-19881201774980448011184625564371 : Int) * 19764773452254445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.hi) - (1 : Rat))) = N3.frac (-19881201774980448011184625564371) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67911244472225486996504576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (191438060723 : Int) * (67911244472225486996504576 : Int) = (23406369028270706254765625 : Int) * 3952954690450889 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.hi) = N3.frac (23406369028270706254765625) (67911244472225486996504576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67911244472225486996504576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19881201774980448011184625564371 : Int) * 67911244472225486996504576 + (23406369028270706254765625 : Int) * 21731598231112155838881464320000) * (21731598231112155838881464320000 : Int) = (-12391163685933822009659625564371 : Int) * 21731598231112155838881464320000 * 67911244472225486996504576 := rfl
  have hBridge77 : ((q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.hi)) = N3.frac (-12391163685933822009659625564371) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5432899557778038959720366080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-626931733668 : Int) * 5432899557778038959720366080000 ≤ (-3097790921492700860569648125433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1741952047166502007636326612992 rfl
  have hInt80 : (-3097790921492700860569648125433 : Int) * 1099511627776 < ((-626931733668 : Int)+1) * 5432899557778038959720366080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3690947510611536952084039467007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.lo))) = N3.frac (-626931733668) 1099511627776 := root129_rdn_cert (-626931733668 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21731598231112155838881464320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-626931733665 : Int)-1) * 21731598231112155838881464320000 < (-12391163685933822009659625564371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4166126902810496422100917551103 rfl
  have hInt84 : (-12391163685933822009659625564371 : Int) * 1099511627776 ≤ (-626931733665 : Int) * 21731598231112155838881464320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17565471328301659416780546768896 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.hi))) = N3.frac (-626931733665) 1099511627776 := root129_rup_cert (-626931733665 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P06.g.lo = N3.frac (-156732933417) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-626931733668 : Int) * 274877906944 = (-156732933417 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.lo))) = q11EdgeS003G011082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P06.g.hi = N3.frac (-626931733665) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-626931733665 : Int) * 1099511627776 = (-626931733665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P06AtanValue.hi))) = q11EdgeS003G011082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P06.l.lo = N3.frac (92147289591) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (92147289591 : Int) * 274877906944 = (92147289591 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.lo) = q11EdgeS003G011082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P06.l.hi = N3.frac (368589158365) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (368589158365 : Int) * 1099511627776 = (368589158365 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P06LogValue.hi) = q11EdgeS003G011082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P06.a.lo = N3.frac (765752242891) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (765752242891 : Int) * 549755813888 = (765752242891 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G011082P06AtanValue.lo = q11EdgeS003G011082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P06.a.hi = N3.frac (191438060723) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (191438060723 : Int) * 137438953472 = (191438060723 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G011082P06AtanValue.hi = q11EdgeS003G011082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P06_exact : edge (q11EdgeS003G011082X - pinnedEdge 6) q11EdgeS003G011082Y = q11EdgeS003G011082P06 := by
  rw [q11EdgeS003G011082P06U_exact]
  exact q11EdgeS003G011082P06AtU_exact

end Li2Lean.P0.Q11Data
end
