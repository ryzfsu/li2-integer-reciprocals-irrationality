/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082P07U : Rat := ((800855190564315025523 : Rat) / 625015534375537150625)
def q11EdgeS000G006082P07LogArgument : Rat := ((641419951140526816533957039271024141423529 : Rat) / 390644418210738261610473768999543937890625)
def q11EdgeS000G006082P07AtanArgument : Rat := ((800855190564315025523 : Rat) / 7135466818750000000)
theorem q11EdgeS000G006082P07U_exact : q11EdgeS000G006082X - pinnedEdge 7 = q11EdgeS000G006082P07U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (36 : Int) * 5000124275004297205000) * (625015534375537150625 : Int) = (800855190564315025523 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 7) = N3.frac (800855190564315025523) (625015534375537150625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P07U = N3.frac (800855190564315025523) (625015534375537150625) := rfl
  have hInt9 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800855190564315025523 : Int) * 625015534375537150625 = (800855190564315025523 : Int) * 625015534375537150625 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 7) = q11EdgeS000G006082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P07LogArgument_exact : q11EdgeS000G006082P07U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P07LogArgument := by
  have hBridge1 : q11EdgeS000G006082P07U = N3.frac (800855190564315025523) (625015534375537150625) := rfl
  have hInt2 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800855190564315025523 : Int) * (800855190564315025523 : Int) * (390644418210738261610473768999543937890625 : Int) = (641369036253805334288605476771024141423529 : Int) * 625015534375537150625 * 625015534375537150625 := rfl
  have hBridge6 : (q11EdgeS000G006082P07U * q11EdgeS000G006082P07U) = N3.frac (641369036253805334288605476771024141423529) (390644418210738261610473768999543937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07U ^ 2) = (q11EdgeS000G006082P07U * q11EdgeS000G006082P07U) := pow_two q11EdgeS000G006082P07U
  have hBridge8 : (q11EdgeS000G006082P07U ^ 2) = N3.frac (641369036253805334288605476771024141423529) (390644418210738261610473768999543937890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641369036253805334288605476771024141423529 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 390644418210738261610473768999543937890625) * (390644418210738261610473768999543937890625 : Int) = (641419951140526816533957039271024141423529 : Int) * 390644418210738261610473768999543937890625 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P07U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (641419951140526816533957039271024141423529) (390644418210738261610473768999543937890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P07LogArgument = N3.frac (641419951140526816533957039271024141423529) (390644418210738261610473768999543937890625) := rfl
  have hInt23 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641419951140526816533957039271024141423529 : Int) * 390644418210738261610473768999543937890625 = (641419951140526816533957039271024141423529 : Int) * 390644418210738261610473768999543937890625 := rfl
  have hBridge26 : ((q11EdgeS000G006082P07U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P07AtanArgument_exact : q11EdgeS000G006082P07U / q11EdgeS000G006082Y = q11EdgeS000G006082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P07U = N3.frac (800855190564315025523) (625015534375537150625) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7135466818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800855190564315025523 : Int) * 1000024855000859441 * (7135466818750000000 : Int) = (800855190564315025523 : Int) * 625015534375537150625 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P07U / q11EdgeS000G006082Y) = N3.frac (800855190564315025523) (7135466818750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P07AtanArgument = N3.frac (800855190564315025523) (7135466818750000000) := rfl
  have hInt10 : (7135466818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7135466818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800855190564315025523 : Int) * 7135466818750000000 = (800855190564315025523 : Int) * 7135466818750000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P07U / q11EdgeS000G006082Y) = q11EdgeS000G006082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P07LogK : Int := 1
def q11EdgeS000G006082P07LogDown : Rat := ((225668364147 : Rat) / 274877906944)
def q11EdgeS000G006082P07LogUp : Rat := ((902673456589 : Rat) / 1099511627776)
def q11EdgeS000G006082P07LogY : Rat := ((-49209542797 : Rat) / 500546271091)
theorem q11EdgeS000G006082P07LogK_exact : logRed q11EdgeS000G006082P07LogArgument = q11EdgeS000G006082P07LogK := by
  have hBridge1 : q11EdgeS000G006082P07LogArgument = N3.frac (641419951140526816533957039271024141423529) (390644418210738261610473768999543937890625) := rfl
  have hInt2 : (390644418210738261610473768999543937890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-56754659132981632659685267965528214515181 : Int) * 641419951140526816533957039271024141423529 + (93188508502983264416980756563380042867958 : Int) * 390644418210738261610473768999543937890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P07LogArgument.num = (641419951140526816533957039271024141423529 : Int) ∧ q11EdgeS000G006082P07LogArgument.den = (390644418210738261610473768999543937890625 : Nat) := N3.canonical hInt2 (-56754659132981632659685267965528214515181) (93188508502983264416980756563380042867958) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641419951140526816533957039271024141423529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641419951140526816533957039271024141423529 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641419951140526816533957039271024141423529 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390644418210738261610473768999543937890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390644418210738261610473768999543937890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390644418210738261610473768999543937890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641419951140526816533957039271024141423529 : Int) * 1 * (390644418210738261610473768999543937890625 : Int) = (641419951140526816533957039271024141423529 : Int) * 390644418210738261610473768999543937890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P07LogArgument / pow2z (0 : Int)) = N3.frac (641419951140526816533957039271024141423529) (390644418210738261610473768999543937890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390644418210738261610473768999543937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390644418210738261610473768999543937890624 rfl
  have hInt41 : (4 : Int) * 390644418210738261610473768999543937890625 < (641419951140526816533957039271024141423529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361682180578627403159976041814896672708086 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G006082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641419951140526816533957039271024141423529 : Int) - (Nat.log2 390644418210738261610473768999543937890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G006082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G006082P07LogDown_exact : rdn (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK) = q11EdgeS000G006082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogArgument = N3.frac (641419951140526816533957039271024141423529) (390644418210738261610473768999543937890625) := rfl
  have hInt10 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781288836421476523220947537999087875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641419951140526816533957039271024141423529 : Int) * 1 * (781288836421476523220947537999087875781250 : Int) = (641419951140526816533957039271024141423529 : Int) * 390644418210738261610473768999543937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK) = N3.frac (641419951140526816533957039271024141423529) (781288836421476523220947537999087875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781288836421476523220947537999087875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902673456588 : Int) * 781288836421476523220947537999087875781250 ≤ (641419951140526816533957039271024141423529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332306114885253253092180144553892156966504 rfl
  have hInt18 : (641419951140526816533957039271024141423529 : Int) * 1099511627776 < ((902673456588 : Int)+1) * 781288836421476523220947537999087875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448982721536223270128767393445195718814745 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK)) = N3.frac (902673456588) 1099511627776 := root129_rdn_cert (902673456588 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P07LogDown = N3.frac (225668364147) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902673456588 : Int) * 274877906944 = (225668364147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK)) = q11EdgeS000G006082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P07LogUp_exact : rup (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK) = q11EdgeS000G006082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogArgument = N3.frac (641419951140526816533957039271024141423529) (390644418210738261610473768999543937890625) := rfl
  have hInt10 : (390644418210738261610473768999543937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781288836421476523220947537999087875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641419951140526816533957039271024141423529 : Int) * 1 * (781288836421476523220947537999087875781250 : Int) = (641419951140526816533957039271024141423529 : Int) * 390644418210738261610473768999543937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK) = N3.frac (641419951140526816533957039271024141423529) (781288836421476523220947537999087875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781288836421476523220947537999087875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902673456589 : Int)-1) * 781288836421476523220947537999087875781250 < (641419951140526816533957039271024141423529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332306114885253253092180144553892156966503 rfl
  have hInt18 : (641419951140526816533957039271024141423529 : Int) * 1099511627776 ≤ (902673456589 : Int) * 781288836421476523220947537999087875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448982721536223270128767393445195718814746 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK)) = N3.frac (902673456589) 1099511627776 := root129_rup_cert (902673456589 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P07LogUp = N3.frac (902673456589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902673456589 : Int) * 1099511627776 = (902673456589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P07LogArgument / pow2z q11EdgeS000G006082P07LogK)) = q11EdgeS000G006082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P07LogY_exact : logCoordinate q11EdgeS000G006082P07LogDown = q11EdgeS000G006082P07LogY := by
  have hBridge1 : q11EdgeS000G006082P07LogDown = N3.frac (225668364147) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225668364147 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49209542797 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P07LogDown - (1 : Rat)) = N3.frac (-49209542797) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225668364147 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500546271091 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P07LogDown + (1 : Rat)) = N3.frac (500546271091) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49209542797 : Int) * 274877906944 * (500546271091 : Int) = (-49209542797 : Int) * 274877906944 * (500546271091 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P07LogDown - (1 : Rat)) / (q11EdgeS000G006082P07LogDown + (1 : Rat))) = N3.frac (-49209542797) (500546271091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P07LogDown = ((q11EdgeS000G006082P07LogDown - (1 : Rat)) / (q11EdgeS000G006082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P07LogDown = N3.frac (-49209542797) (500546271091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt23 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49209542797 : Int) * 500546271091 = (-49209542797 : Int) * 500546271091 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P07LogDown = q11EdgeS000G006082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P07LogH0 : Rat := ((3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388 : Rat) / 3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465)
def q11EdgeS000G006082P07LogH1 : Rat := ((4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947 : Rat) / 13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265)
def q11EdgeS000G006082P07LogH2 : Rat := ((10975115921552037504474155817463137245049302403591123198317386592400520288 : Rat) / 54496501285771509132482548256979868935424320664161271513761099827137912065)
def q11EdgeS000G006082P07LogH3 : Rat := ((6261671512282757692408359897944775243618466414175 : Rat) / 43502093358413489734648329840019255587339970499973)
def q11EdgeS000G006082P07LogH4 : Rat := ((2777806476454761456881972 : Rat) / 24804110380807381370697819)
def q11EdgeS000G006082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P07LogP1 : Rat := ((2421579102289774583209 : Rat) / 250546569503104862330281)
def q11EdgeS000G006082P07LogP2 : Rat := ((5864045348646550554063318305709949664737681 : Rat) / 62773583489774155461253001212148997961529538961)
def q11EdgeS000G006082P07LogP3 : Rat := ((14200249671162042102928982072940507465033275330486192796092198329 : Rat) / 15727705998779656315290778717743107917871376815053758012629466039578041)
def q11EdgeS000G006082P07LogP4 : Rat := ((34387027850983244642021676035042928224912543662650478474767592987562555652722541257761 : Rat) / 3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521)
def q11EdgeS000G006082P07LogP5 : Rat := ((83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049 : Rat) / 987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401)
def q11EdgeS000G006082P07LogP6 : Rat := ((201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241 : Rat) / 247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681)
theorem q11EdgeS000G006082P07LogH6_exact : hsum (q11EdgeS000G006082P07LogY ^ 2) 6 0 = q11EdgeS000G006082P07LogH6 := by
  have hBridge1 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt2 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge6 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge8 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P07LogH5_exact : hsum (q11EdgeS000G006082P07LogY ^ 2) 5 1 = q11EdgeS000G006082P07LogH5 := by
  have hBridge1 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt2 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge6 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge8 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421579102289774583209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250546569503104862330281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH6)) = q11EdgeS000G006082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 5 0 q11EdgeS000G006082P07LogH6 q11EdgeS000G006082P07LogH5 q11EdgeS000G006082P07LogH6_exact hBridge32
theorem q11EdgeS000G006082P07LogH4_exact : hsum (q11EdgeS000G006082P07LogY ^ 2) 4 2 = q11EdgeS000G006082P07LogH4 := by
  have hBridge1 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt2 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge6 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge8 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogH4 = N3.frac (2777806476454761456881972) (24804110380807381370697819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756012264534153485633091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421579102289774583209 : Int) * (1 : Int) * (2756012264534153485633091 : Int) = (2421579102289774583209 : Int) * 250546569503104862330281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH5) = N3.frac (2421579102289774583209) (2756012264534153485633091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2756012264534153485633091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24804110380807381370697819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2756012264534153485633091 + (2421579102289774583209 : Int) * 9) * (24804110380807381370697819 : Int) = (2777806476454761456881972 : Int) * 9 * 2756012264534153485633091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH5)) = N3.frac (2777806476454761456881972) (24804110380807381370697819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24804110380807381370697819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24804110380807381370697819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2777806476454761456881972 : Int) * 24804110380807381370697819 = (2777806476454761456881972 : Int) * 24804110380807381370697819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH5)) = q11EdgeS000G006082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 4 1 q11EdgeS000G006082P07LogH5 q11EdgeS000G006082P07LogH4 q11EdgeS000G006082P07LogH5_exact hBridge32
theorem q11EdgeS000G006082P07LogH3_exact : hsum (q11EdgeS000G006082P07LogY ^ 2) 3 3 = q11EdgeS000G006082P07LogH3 := by
  have hBridge1 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt2 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge6 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge8 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogH3 = N3.frac (6261671512282757692408359897944775243618466414175) (43502093358413489734648329840019255587339970499973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P07LogH4 = N3.frac (2777806476454761456881972) (24804110380807381370697819) := rfl
  have hInt19 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24804110380807381370697819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6214584765487641390664047120002750798191424357139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421579102289774583209 : Int) * (2777806476454761456881972 : Int) * (6214584765487641390664047120002750798191424357139 : Int) = (6726678113588043106330396848860635061006008148 : Int) * 250546569503104862330281 * 24804110380807381370697819 := rfl
  have hBridge23 : ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH4) = N3.frac (6726678113588043106330396848860635061006008148) (6214584765487641390664047120002750798191424357139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6214584765487641390664047120002750798191424357139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43502093358413489734648329840019255587339970499973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6214584765487641390664047120002750798191424357139 + (6726678113588043106330396848860635061006008148 : Int) * 7) * (43502093358413489734648329840019255587339970499973 : Int) = (6261671512282757692408359897944775243618466414175 : Int) * 7 * 6214584765487641390664047120002750798191424357139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH4)) = N3.frac (6261671512282757692408359897944775243618466414175) (43502093358413489734648329840019255587339970499973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43502093358413489734648329840019255587339970499973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43502093358413489734648329840019255587339970499973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6261671512282757692408359897944775243618466414175 : Int) * 43502093358413489734648329840019255587339970499973 = (6261671512282757692408359897944775243618466414175 : Int) * 43502093358413489734648329840019255587339970499973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH4)) = q11EdgeS000G006082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 3 2 q11EdgeS000G006082P07LogH4 q11EdgeS000G006082P07LogH3 q11EdgeS000G006082P07LogH4_exact hBridge32
theorem q11EdgeS000G006082P07LogH2_exact : hsum (q11EdgeS000G006082P07LogY ^ 2) 2 4 = q11EdgeS000G006082P07LogH2 := by
  have hBridge1 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt2 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge6 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge8 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogH2 = N3.frac (10975115921552037504474155817463137245049302403591123198317386592400520288) (54496501285771509132482548256979868935424320664161271513761099827137912065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P07LogH3 = N3.frac (6261671512282757692408359897944775243618466414175) (43502093358413489734648329840019255587339970499973) := rfl
  have hInt19 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43502093358413489734648329840019255587339970499973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10899300257154301826496509651395973787084864132832254302752219965427582413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421579102289774583209 : Int) * (6261671512282757692408359897944775243618466414175 : Int) * (10899300257154301826496509651395973787084864132832254302752219965427582413 : Int) = (15163132879547135595529233213432691592887654151773779113033325394587575 : Int) * 250546569503104862330281 * 43502093358413489734648329840019255587339970499973 := rfl
  have hBridge23 : ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH3) = N3.frac (15163132879547135595529233213432691592887654151773779113033325394587575) (10899300257154301826496509651395973787084864132832254302752219965427582413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10899300257154301826496509651395973787084864132832254302752219965427582413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54496501285771509132482548256979868935424320664161271513761099827137912065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10899300257154301826496509651395973787084864132832254302752219965427582413 + (15163132879547135595529233213432691592887654151773779113033325394587575 : Int) * 5) * (54496501285771509132482548256979868935424320664161271513761099827137912065 : Int) = (10975115921552037504474155817463137245049302403591123198317386592400520288 : Int) * 5 * 10899300257154301826496509651395973787084864132832254302752219965427582413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH3)) = N3.frac (10975115921552037504474155817463137245049302403591123198317386592400520288) (54496501285771509132482548256979868935424320664161271513761099827137912065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54496501285771509132482548256979868935424320664161271513761099827137912065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54496501285771509132482548256979868935424320664161271513761099827137912065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10975115921552037504474155817463137245049302403591123198317386592400520288 : Int) * 54496501285771509132482548256979868935424320664161271513761099827137912065 = (10975115921552037504474155817463137245049302403591123198317386592400520288 : Int) * 54496501285771509132482548256979868935424320664161271513761099827137912065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH3)) = q11EdgeS000G006082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 2 3 q11EdgeS000G006082P07LogH3 q11EdgeS000G006082P07LogH2 q11EdgeS000G006082P07LogH3_exact hBridge32
theorem q11EdgeS000G006082P07LogH1_exact : hsum (q11EdgeS000G006082P07LogY ^ 2) 1 5 = q11EdgeS000G006082P07LogH1 := by
  have hBridge1 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt2 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge6 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge8 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogH1 = N3.frac (4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947) (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P07LogH2 = N3.frac (10975115921552037504474155817463137245049302403591123198317386592400520288) (54496501285771509132482548256979868935424320664161271513761099827137912065) := rfl
  have hInt19 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54496501285771509132482548256979868935424320664161271513761099827137912065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421579102289774583209 : Int) * (10975115921552037504474155817463137245049302403591123198317386592400520288 : Int) * (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) = (26577111360838195068193048834924194782686746939120359792409604565056683693258806909249948644192 : Int) * 250546569503104862330281 * 54496501285771509132482548256979868935424320664161271513761099827137912065 := rfl
  have hBridge23 : ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH2) = N3.frac (26577111360838195068193048834924194782686746939120359792409604565056683693258806909249948644192) (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 + (26577111360838195068193048834924194782686746939120359792409604565056683693258806909249948644192 : Int) * 3) * (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) = (4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947 : Int) * 3 * 13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH2)) = N3.frac (4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947) (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947 : Int) * 13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 = (4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947 : Int) * 13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH2)) = q11EdgeS000G006082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 1 4 q11EdgeS000G006082P07LogH2 q11EdgeS000G006082P07LogH1 q11EdgeS000G006082P07LogH2_exact hBridge32
theorem q11EdgeS000G006082P07LogH0_exact : hsum (q11EdgeS000G006082P07LogY ^ 2) 0 6 = q11EdgeS000G006082P07LogH0 := by
  have hBridge1 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt2 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge6 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge8 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P07LogH0 = N3.frac (3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388) (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P07LogH1 = N3.frac (4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947) (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265) := rfl
  have hInt19 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2421579102289774583209 : Int) * (4577880927051369831053434890487760338069990786925692256958331188335408385042068107388215536890947 : Int) * (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) = (11085700785718537200969009802248844862253654013631903712085371290681750062033520166984363620956638918950426330610308923 : Int) * 250546569503104862330281 * 13653911447071594907955725524958508429861912119959715691497764751311055104046427901436896764740265 := rfl
  have hBridge23 : ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH1) = N3.frac (11085700785718537200969009802248844862253654013631903712085371290681750062033520166984363620956638918950426330610308923) (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 + (11085700785718537200969009802248844862253654013631903712085371290681750062033520166984363620956638918950426330610308923 : Int) * 1) * (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) = (3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388 : Int) * 1 * 3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH1)) = N3.frac (3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388) (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388 : Int) * 3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 = (3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388 : Int) * 3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P07LogY ^ 2) * q11EdgeS000G006082P07LogH1)) = q11EdgeS000G006082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 0 5 q11EdgeS000G006082P07LogH1 q11EdgeS000G006082P07LogH0 q11EdgeS000G006082P07LogH1_exact hBridge32
theorem q11EdgeS000G006082P07LogP0_exact : (q11EdgeS000G006082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P07LogP0 := by
  have hBridge1 : q11EdgeS000G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P07LogP1_exact : (q11EdgeS000G006082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P07LogP1 := by
  have hBridge1 : q11EdgeS000G006082P07LogP1 = N3.frac (2421579102289774583209) (250546569503104862330281) := rfl
  have hBridge2 : q11EdgeS000G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt4 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge8 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge10 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2421579102289774583209 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 1 * 250546569503104862330281 := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogP0 * (q11EdgeS000G006082P07LogY ^ 2)) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2421579102289774583209 : Int) * 250546569503104862330281 = (2421579102289774583209 : Int) * 250546569503104862330281 := rfl
  have hBridge19 : (q11EdgeS000G006082P07LogP0 * (q11EdgeS000G006082P07LogY ^ 2)) = q11EdgeS000G006082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 0 q11EdgeS000G006082P07LogP0 q11EdgeS000G006082P07LogP1 q11EdgeS000G006082P07LogP0_exact hBridge19
theorem q11EdgeS000G006082P07LogP2_exact : (q11EdgeS000G006082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P07LogP2 := by
  have hBridge1 : q11EdgeS000G006082P07LogP2 = N3.frac (5864045348646550554063318305709949664737681) (62773583489774155461253001212148997961529538961) := rfl
  have hBridge2 : q11EdgeS000G006082P07LogP1 = N3.frac (2421579102289774583209) (250546569503104862330281) := rfl
  have hBridge3 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt4 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge8 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge10 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge9.trans hBridge8
  have hInt11 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62773583489774155461253001212148997961529538961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2421579102289774583209 : Int) * (2421579102289774583209 : Int) * (62773583489774155461253001212148997961529538961 : Int) = (5864045348646550554063318305709949664737681 : Int) * 250546569503104862330281 * 250546569503104862330281 := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogP1 * (q11EdgeS000G006082P07LogY ^ 2)) = N3.frac (5864045348646550554063318305709949664737681) (62773583489774155461253001212148997961529538961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62773583489774155461253001212148997961529538961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62773583489774155461253001212148997961529538961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5864045348646550554063318305709949664737681 : Int) * 62773583489774155461253001212148997961529538961 = (5864045348646550554063318305709949664737681 : Int) * 62773583489774155461253001212148997961529538961 := rfl
  have hBridge19 : (q11EdgeS000G006082P07LogP1 * (q11EdgeS000G006082P07LogY ^ 2)) = q11EdgeS000G006082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 1 q11EdgeS000G006082P07LogP1 q11EdgeS000G006082P07LogP2 q11EdgeS000G006082P07LogP1_exact hBridge19
theorem q11EdgeS000G006082P07LogP3_exact : (q11EdgeS000G006082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P07LogP3 := by
  have hBridge1 : q11EdgeS000G006082P07LogP3 = N3.frac (14200249671162042102928982072940507465033275330486192796092198329) (15727705998779656315290778717743107917871376815053758012629466039578041) := rfl
  have hBridge2 : q11EdgeS000G006082P07LogP2 = N3.frac (5864045348646550554063318305709949664737681) (62773583489774155461253001212148997961529538961) := rfl
  have hBridge3 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt4 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge8 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge10 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge9.trans hBridge8
  have hInt11 : (62773583489774155461253001212148997961529538961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15727705998779656315290778717743107917871376815053758012629466039578041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5864045348646550554063318305709949664737681 : Int) * (2421579102289774583209 : Int) * (15727705998779656315290778717743107917871376815053758012629466039578041 : Int) = (14200249671162042102928982072940507465033275330486192796092198329 : Int) * 62773583489774155461253001212148997961529538961 * 250546569503104862330281 := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogP2 * (q11EdgeS000G006082P07LogY ^ 2)) = N3.frac (14200249671162042102928982072940507465033275330486192796092198329) (15727705998779656315290778717743107917871376815053758012629466039578041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15727705998779656315290778717743107917871376815053758012629466039578041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15727705998779656315290778717743107917871376815053758012629466039578041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14200249671162042102928982072940507465033275330486192796092198329 : Int) * 15727705998779656315290778717743107917871376815053758012629466039578041 = (14200249671162042102928982072940507465033275330486192796092198329 : Int) * 15727705998779656315290778717743107917871376815053758012629466039578041 := rfl
  have hBridge19 : (q11EdgeS000G006082P07LogP2 * (q11EdgeS000G006082P07LogY ^ 2)) = q11EdgeS000G006082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 2 q11EdgeS000G006082P07LogP2 q11EdgeS000G006082P07LogP3 q11EdgeS000G006082P07LogP2_exact hBridge19
theorem q11EdgeS000G006082P07LogP4_exact : (q11EdgeS000G006082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P07LogP4 := by
  have hBridge1 : q11EdgeS000G006082P07LogP4 = N3.frac (34387027850983244642021676035042928224912543662650478474767592987562555652722541257761) (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521) := rfl
  have hBridge2 : q11EdgeS000G006082P07LogP3 = N3.frac (14200249671162042102928982072940507465033275330486192796092198329) (15727705998779656315290778717743107917871376815053758012629466039578041) := rfl
  have hBridge3 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt4 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge8 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge10 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge9.trans hBridge8
  have hInt11 : (15727705998779656315290778717743107917871376815053758012629466039578041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14200249671162042102928982072940507465033275330486192796092198329 : Int) * (2421579102289774583209 : Int) * (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 : Int) = (34387027850983244642021676035042928224912543662650478474767592987562555652722541257761 : Int) * 15727705998779656315290778717743107917871376815053758012629466039578041 * 250546569503104862330281 := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogP3 * (q11EdgeS000G006082P07LogY ^ 2)) = N3.frac (34387027850983244642021676035042928224912543662650478474767592987562555652722541257761) (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34387027850983244642021676035042928224912543662650478474767592987562555652722541257761 : Int) * 3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 = (34387027850983244642021676035042928224912543662650478474767592987562555652722541257761 : Int) * 3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 := rfl
  have hBridge19 : (q11EdgeS000G006082P07LogP3 * (q11EdgeS000G006082P07LogY ^ 2)) = q11EdgeS000G006082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 3 q11EdgeS000G006082P07LogP3 q11EdgeS000G006082P07LogP4 q11EdgeS000G006082P07LogP3_exact hBridge19
theorem q11EdgeS000G006082P07LogP5_exact : (q11EdgeS000G006082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P07LogP5 := by
  have hBridge1 : q11EdgeS000G006082P07LogP5 = N3.frac (83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049) (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401) := rfl
  have hBridge2 : q11EdgeS000G006082P07LogP4 = N3.frac (34387027850983244642021676035042928224912543662650478474767592987562555652722541257761) (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521) := rfl
  have hBridge3 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt4 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge8 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge10 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge9.trans hBridge8
  have hInt11 : (3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34387027850983244642021676035042928224912543662650478474767592987562555652722541257761 : Int) * (2421579102289774583209 : Int) * (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 : Int) = (83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049 : Int) * 3940522784147646438082460468963494496352644190464564413130668037896408399436198528553216959521 * 250546569503104862330281 := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogP4 * (q11EdgeS000G006082P07LogY ^ 2)) = N3.frac (83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049) (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049 : Int) * 987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 = (83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049 : Int) * 987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 := rfl
  have hBridge19 : (q11EdgeS000G006082P07LogP4 * (q11EdgeS000G006082P07LogY ^ 2)) = q11EdgeS000G006082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 4 q11EdgeS000G006082P07LogP4 q11EdgeS000G006082P07LogP5 q11EdgeS000G006082P07LogP4_exact hBridge19
theorem q11EdgeS000G006082P07LogP6_exact : (q11EdgeS000G006082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P07LogP6 := by
  have hBridge1 : q11EdgeS000G006082P07LogP6 = N3.frac (201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241) (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681) := rfl
  have hBridge2 : q11EdgeS000G006082P07LogP5 = N3.frac (83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049) (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401) := rfl
  have hBridge3 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hInt4 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge8 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge10 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge9.trans hBridge8
  have hInt11 : (987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83270908033797482040588106394458488242532359715933871155118594185793435967455965999209374249709000411535049 : Int) * (2421579102289774583209 : Int) * (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 : Int) = (201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241 : Int) * 987284465617016577314568664104271164386185323773667614318011496401949632008414564050310244207154797733957341709555401 * 250546569503104862330281 := rfl
  have hBridge15 : (q11EdgeS000G006082P07LogP5 * (q11EdgeS000G006082P07LogY ^ 2)) = N3.frac (201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241) (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241 : Int) * 247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 = (201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241 : Int) * 247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 := rfl
  have hBridge19 : (q11EdgeS000G006082P07LogP5 * (q11EdgeS000G006082P07LogY ^ 2)) = q11EdgeS000G006082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07LogY ^ 2) 5 q11EdgeS000G006082P07LogP5 q11EdgeS000G006082P07LogP6 q11EdgeS000G006082P07LogP5_exact hBridge19
def q11EdgeS000G006082P07LogPositive : QI := ⟨((136308287873 : Rat) / 274877906944), ((545233151495 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P07LogPositive_exact : logPos q11EdgeS000G006082P07LogArgument q11EdgeS000G006082P07LogK = q11EdgeS000G006082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P07LogArgument q11EdgeS000G006082P07LogK q11EdgeS000G006082P07LogDown q11EdgeS000G006082P07LogUp q11EdgeS000G006082P07LogY q11EdgeS000G006082P07LogH0 q11EdgeS000G006082P07LogP6 q11EdgeS000G006082P07LogPositive
    q11EdgeS000G006082P07LogDown_exact q11EdgeS000G006082P07LogUp_exact q11EdgeS000G006082P07LogY_exact q11EdgeS000G006082P07LogH0_exact q11EdgeS000G006082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P07LogDown = N3.frac (225668364147) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G006082P07LogUp = N3.frac (902673456589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082P07LogY = N3.frac (-49209542797) (500546271091) := rfl
  have hBridge7 : q11EdgeS000G006082P07LogH0 = N3.frac (3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388) (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465) := rfl
  have hBridge8 : q11EdgeS000G006082P07LogP6 = N3.frac (201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241) (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225668364147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225668364146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500546271091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500546271090 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49209542797 : Int) * 1 < (0 : Int) * 500546271091 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49209542796 rfl
  have hBridge16 : q11EdgeS000G006082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082P07LogY) = N3.frac (49209542797) (500546271091) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49209542797) (500546271091))
  have hInt18 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49209542797 : Int) * (3432026374148680977595949430923548429460385800889390187323995206323437224971189984601309359798748013067112615354219773388 : Int) * (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 : Int) = (-168888448739102251008107671694880151674632990684997567086351989010596029146362690639255903923253161656044793478492077253080427686236 : Int) * 500546271091 * 3420940673362962440394980421121299584598132146875758283611909835032755474909156464434324996177791374148162189023609464465 := rfl
  have hBridge22 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0) = N3.frac (-168888448739102251008107671694880151674632990684997567086351989010596029146362690639255903923253161656044793478492077253080427686236) (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168888448739102251008107671694880151674632990684997567086351989010596029146362690639255903923253161656044793478492077253080427686236 : Int) * (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 : Int) = (-337776897478204502016215343389760303349265981369995134172703978021192058292725381278511807846506323312089586956984154506160855372472 : Int) * 1 * 1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) = N3.frac (-337776897478204502016215343389760303349265981369995134172703978021192058292725381278511807846506323312089586956984154506160855372472) (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123815494011141363034960857195925066186637231539411813550762480103986779129076600764458144442914932550919574650329149338517338219644378963279533572739971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49209542797 : Int) * (201647090723337684878637109278398325086325826024584160246575787162116487844720822985345551441073616624617797082734576299870392241 : Int) * (123815494011141363034960857195925066186637231539411813550762480103986779129076600764458144442914932550919574650329149338517338219644378963279533572739971 : Int) = (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077 : Int) * 500546271091 * 247360735984049586617362583076250848998330474587760419782003094582687436546804369338112493566347426922259418451253515101011047878633329397681 := rfl
  have hBridge32 : ((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) = N3.frac (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077) (123815494011141363034960857195925066186637231539411813550762480103986779129076600764458144442914932550919574650329149338517338219644378963279533572739971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500546271091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49209542797 : Int) * (-49209542797 : Int) * (250546569503104862330281 : Int) = (2421579102289774583209 : Int) * 500546271091 * 500546271091 := rfl
  have hBridge37 : (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) = N3.frac (2421579102289774583209) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082P07LogY ^ 2) = (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogY) := pow_two q11EdgeS000G006082P07LogY
  have hBridge39 : (q11EdgeS000G006082P07LogY ^ 2) = N3.frac (2421579102289774583209) (250546569503104862330281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250546569503104862330281 - (2421579102289774583209 : Int) * 1) * (250546569503104862330281 : Int) = (248124990400815087747072 : Int) * 1 * 250546569503104862330281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2)) = N3.frac (248124990400815087747072) (250546569503104862330281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (123815494011141363034960857195925066186637231539411813550762480103986779129076600764458144442914932550919574650329149338517338219644378963279533572739971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250546569503104862330281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (122618794278106905841391517920289121950355035739206548435284917379785835227110636326566985139796095551443565290513542651566879895835350208659123551076352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (248124990400815087747072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077 : Int) * 250546569503104862330281 * (122618794278106905841391517920289121950355035739206548435284917379785835227110636326566985139796095551443565290513542651566879895835350208659123551076352 : Int) = (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077 : Int) * 123815494011141363034960857195925066186637231539411813550762480103986779129076600764458144442914932550919574650329149338517338219644378963279533572739971 * (248124990400815087747072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))) = N3.frac (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077) (122618794278106905841391517920289121950355035739206548435284917379785835227110636326566985139796095551443565290513542651566879895835350208659123551076352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (122618794278106905841391517920289121950355035739206548435284917379785835227110636326566985139796095551443565290513542651566879895835350208659123551076352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077 : Int) * (61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 : Int) = (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077 : Int) * 1 * 122618794278106905841391517920289121950355035739206548435284917379785835227110636326566985139796095551443565290513542651566879895835350208659123551076352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2)))) = N3.frac (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077) (61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G006082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G006082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G006082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902673456589 : Int) * 274877906944 - (225668364147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G006082P07LogUp - q11EdgeS000G006082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902673456588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225668364147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (902673456588 : Int) = (1 : Int) * 1099511627776 * (225668364147 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082P07LogUp - q11EdgeS000G006082P07LogDown) / q11EdgeS000G006082P07LogDown) = N3.frac (1) (902673456588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-337776897478204502016215343389760303349265981369995134172703978021192058292725381278511807846506323312089586956984154506160855372472 : Int) * 61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 - (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077 : Int) * 1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315) * (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 : Int) = (-4656160524692520011283039883177763358181840959184316572148526776679691810718379118389921017941365360815065111301192467585555628043123242280447984828737533 : Int) * 1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 * 61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) = N3.frac (-4656160524692520011283039883177763358181840959184316572148526776679691810718379118389921017941365360815065111301192467585555628043123242280447984828737533) (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2251064100125844895788943023648801419777235448817945535067782077370526626703147649084486450139117087712563163607011505167639196390943995968521240576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4656160524692520011283039883177763358181840959184316572148526776679691810718379118389921017941365360815065111301192467585555628043123242280447984828737533 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760) * (2251064100125844895788943023648801419777235448817945535067782077370526626703147649084486450139117087712563163607011505167639196390943995968521240576000000000000000000000 : Int) = (1116272663715549284172666461076529003246508984419320296173065682160402321624988408585719383144072443923459657765806882641077349786560837574253499266512338549867310226067 : Int) * 23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) + ((q11EdgeS000G006082P07LogK : Rat) * L2.lo)) = N3.frac (1116272663715549284172666461076529003246508984419320296173065682160402321624988408585719383144072443923459657765806882641077349786560837574253499266512338549867310226067) (2251064100125844895788943023648801419777235448817945535067782077370526626703147649084486450139117087712563163607011505167639196390943995968521240576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-337776897478204502016215343389760303349265981369995134172703978021192058292725381278511807846506323312089586956984154506160855372472 : Int) * 61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 + (9922961140840627490718192580067708165948669455243150607782177271058134485694119629214423217473077160916700169310688882220133972536666238077 : Int) * 1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315) * (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 : Int) = (-4656160524684879331204592600009910349895188823896536096667989550711699534219664354835936545826870254937610841887286608455186397603813739121594751825418243 : Int) * 1712339097675365480328796798986219364066482341882315134524995882922554710808593080244878739502406299998007400266447607599411221281315 * 61309397139053452920695758960144560975177517869603274217642458689892917613555318163283492569898047775721782645256771325783439947917675104329561775538176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) = N3.frac (-4656160524684879331204592600009910349895188823896536096667989550711699534219664354835936545826870254937610841887286608455186397603813739121594751825418243) (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902673456588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (874226588834651087943254340727987258349753495548046687918235059096621232637733240476449801459657347913069863645328035571356458516603885746921529021562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4656160524684879331204592600009910349895188823896536096667989550711699534219664354835936545826870254937610841887286608455186397603813739121594751825418243 : Int) * 902673456588 + (1 : Int) * 23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760) * (874226588834651087943254340727987258349753495548046687918235059096621232637733240476449801459657347913069863645328035571356458516603885746921529021562880 : Int) = (-172450389802175192951718692923776496767650575617784799072885731891899890855979401799363095771968210876517466457152731124768500433295236459415948221896249 : Int) * 23604117898535579374467867199655655975443344379797260573792346595608773281218797492864144639410748393652886318423856960426624379948304915166881283582197760 * 902673456588 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) + ((q11EdgeS000G006082P07LogUp - q11EdgeS000G006082P07LogDown) / q11EdgeS000G006082P07LogDown)) = N3.frac (-172450389802175192951718692923776496767650575617784799072885731891899890855979401799363095771968210876517466457152731124768500433295236459415948221896249) (874226588834651087943254340727987258349753495548046687918235059096621232637733240476449801459657347913069863645328035571356458516603885746921529021562880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (874226588834651087943254340727987258349753495548046687918235059096621232637733240476449801459657347913069863645328035571356458516603885746921529021562880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83372744449105366510701593468474126658416127733997982780288225087797282470486949966092090745893225470835672726185611302505155421886814665500786688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-172450389802175192951718692923776496767650575617784799072885731891899890855979401799363095771968210876517466457152731124768500433295236459415948221896249 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 874226588834651087943254340727987258349753495548046687918235059096621232637733240476449801459657347913069863645328035571356458516603885746921529021562880) * (83372744449105366510701593468474126658416127733997982780288225087797282470486949966092090745893225470835672726185611302505155421886814665500786688000000000000000000000 : Int) = (41343431989584138176588193974785127590009397341299108724084573559755580570726628026660350815017952863328771247199258639487380394972708960071310748652392966615971911959 : Int) * 874226588834651087943254340727987258349753495548046687918235059096621232637733240476449801459657347913069863645328035571356458516603885746921529021562880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) + ((q11EdgeS000G006082P07LogUp - q11EdgeS000G006082P07LogDown) / q11EdgeS000G006082P07LogDown)) + ((q11EdgeS000G006082P07LogK : Rat) * L2.hi)) = N3.frac (41343431989584138176588193974785127590009397341299108724084573559755580570726628026660350815017952863328771247199258639487380394972708960071310748652392966615971911959) (83372744449105366510701593468474126658416127733997982780288225087797282470486949966092090745893225470835672726185611302505155421886814665500786688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2251064100125844895788943023648801419777235448817945535067782077370526626703147649084486450139117087712563163607011505167639196390943995968521240576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545233151492 : Int) * 2251064100125844895788943023648801419777235448817945535067782077370526626703147649084486450139117087712563163607011505167639196390943995968521240576000000000000000000000 ≤ (1116272663715549284172666461076529003246508984419320296173065682160402321624988408585719383144072443923459657765806882641077349786560837574253499266512338549867310226067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1617599352452369592912266554017781689987970738944847720940991707883455894690637212971177984039805128989719776300792004324925279328829420393018065961001615473697716436992 rfl
  have hInt115 : (1116272663715549284172666461076529003246508984419320296173065682160402321624988408585719383144072443923459657765806882641077349786560837574253499266512338549867310226067 : Int) * 1099511627776 < ((545233151492 : Int)+1) * 2251064100125844895788943023648801419777235448817945535067782077370526626703147649084486450139117087712563163607011505167639196390943995968521240576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633464747673475302876676469631019729789264709873097814126790369487070732012510436113308466099311958722843387306219500842713917062114575575503174614998384526302283563007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) + ((q11EdgeS000G006082P07LogK : Rat) * L2.lo))) = N3.frac (545233151492) 1099511627776 := root129_rdn_cert (545233151492 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83372744449105366510701593468474126658416127733997982780288225087797282470486949966092090745893225470835672726185611302505155421886814665500786688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545233151495 : Int)-1) * 83372744449105366510701593468474126658416127733997982780288225087797282470486949966092090745893225470835672726185611302505155421886814665500786688000000000000000000000 < (41343431989584138176588193974785127590009397341299108724084573559755580570726628026660350815017952863328771247199258639487380394972708960071310748652392966615971911959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24392172352833607416276722959535862984772584180938783898322034027032101888697972888801157933411505566239159661408700428923931948215706654235277249540903198335050973183 rfl
  have hInt119 : (41343431989584138176588193974785127590009397341299108724084573559755580570726628026660350815017952863328771247199258639487380394972708960071310748652392966615971911959 : Int) * 1099511627776 ≤ (545233151495 : Int) * 83372744449105366510701593468474126658416127733997982780288225087797282470486949966092090745893225470835672726185611302505155421886814665500786688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58980572096271759094424870508938263673643543553059198881966191060765180581788977077290932812481719904596513064776910873581223473671108011265509438459096801664949026816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) + ((q11EdgeS000G006082P07LogUp - q11EdgeS000G006082P07LogDown) / q11EdgeS000G006082P07LogDown)) + ((q11EdgeS000G006082P07LogK : Rat) * L2.hi))) = N3.frac (545233151495) 1099511627776 := root129_rup_cert (545233151495 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082P07LogPositive.lo = N3.frac (136308287873) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G006082P07LogPositive.hi = N3.frac (545233151495) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545233151492 : Int) * 274877906944 = (136308287873 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) + ((q11EdgeS000G006082P07LogK : Rat) * L2.lo))) = q11EdgeS000G006082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545233151495 : Int) * 1099511627776 = (545233151495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082P07LogY * q11EdgeS000G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P07LogY) * q11EdgeS000G006082P07LogP6) / ((1 : Rat) - (q11EdgeS000G006082P07LogY ^ 2))))) + ((q11EdgeS000G006082P07LogUp - q11EdgeS000G006082P07LogDown) / q11EdgeS000G006082P07LogDown)) + ((q11EdgeS000G006082P07LogK : Rat) * L2.hi))) = q11EdgeS000G006082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082P07LogValue : QI := ⟨((136308287873 : Rat) / 274877906944), ((545233151495 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P07LogValue_exact : logI q11EdgeS000G006082P07LogArgument = q11EdgeS000G006082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P07LogArgument q11EdgeS000G006082P07LogK q11EdgeS000G006082P07LogPositive q11EdgeS000G006082P07LogValue q11EdgeS000G006082P07LogK_exact q11EdgeS000G006082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P07LogArgument = N3.frac (641419951140526816533957039271024141423529) (390644418210738261610473768999543937890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390644418210738261610473768999543937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390644418210738261610473768999543937890624 rfl
  have hInt7 : (0 : Int) * 390644418210738261610473768999543937890625 < (641419951140526816533957039271024141423529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641419951140526816533957039271024141423528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P07LogPositive.lo = N3.frac (136308287873) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G006082P07LogPositive.hi = N3.frac (545233151495) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082P07LogValue.lo = N3.frac (136308287873) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G006082P07LogValue.hi = N3.frac (545233151495) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136308287873 : Int) * 274877906944 = (136308287873 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G006082P07LogPositive.lo = q11EdgeS000G006082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545233151495 : Int) * 1099511627776 = (545233151495 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082P07LogPositive.hi = q11EdgeS000G006082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P07AtanMagnitude : Rat := ((800855190564315025523 : Rat) / 7135466818750000000)
def q11EdgeS000G006082P07AtanReduced : Rat := ((7135466818750000000 : Rat) / 800855190564315025523)
def q11EdgeS000G006082P07AtanRatio : Rat := ((7135466818750000000 : Rat) / 800855190564315025523)
def q11EdgeS000G006082P07AtanDown : Rat := ((9796438643 : Rat) / 1099511627776)
def q11EdgeS000G006082P07AtanUp : Rat := ((2449109661 : Rat) / 274877906944)
def q11EdgeS000G006082P07AtanIndex : Nat := 0
theorem q11EdgeS000G006082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P07AtanArgument = q11EdgeS000G006082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P07AtanArgument = N3.frac (800855190564315025523) (7135466818750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7135466818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7135466818749999999 rfl
  have hInt5 : (0 : Int) * 7135466818750000000 ≤ (800855190564315025523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800855190564315025523 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P07AtanMagnitude = N3.frac (800855190564315025523) (7135466818750000000) := rfl
  have hInt8 : (7135466818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7135466818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800855190564315025523 : Int) * 7135466818750000000 = (800855190564315025523 : Int) * 7135466818750000000 := rfl
  have hBridge11 : q11EdgeS000G006082P07AtanArgument = q11EdgeS000G006082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P07AtanMagnitude = q11EdgeS000G006082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P07AtanMagnitude = N3.frac (800855190564315025523) (7135466818750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7135466818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7135466818749999999 rfl
  have hInt5 : (1 : Int) * 7135466818750000000 < (800855190564315025523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793719723745565025522 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7135466818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7135466818750000000 * (800855190564315025523 : Int) = (7135466818750000000 : Int) * 1 * (800855190564315025523 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P07AtanMagnitude) = N3.frac (7135466818750000000) (800855190564315025523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P07AtanReduced = N3.frac (7135466818750000000) (800855190564315025523) := rfl
  have hInt14 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7135466818750000000 : Int) * 800855190564315025523 = (7135466818750000000 : Int) * 800855190564315025523 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P07AtanMagnitude) = q11EdgeS000G006082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P07AtanIndex_exact : atIdx q11EdgeS000G006082P07AtanReduced = q11EdgeS000G006082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P07AtanReduced = N3.frac (7135466818750000000) (800855190564315025523) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800855190564315025523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800855190564315025522 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7135466818750000000 : Int) * 8 < (1 : Int) * 800855190564315025523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743771456014315025522 rfl
  have hBridge13 : q11EdgeS000G006082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P07AtanIndex]
theorem q11EdgeS000G006082P07AtanRatio_exact : (q11EdgeS000G006082P07AtanReduced - (q11EdgeS000G006082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P07AtanReduced * ((q11EdgeS000G006082P07AtanIndex : Rat) / 4)) = q11EdgeS000G006082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P07AtanReduced = N3.frac (7135466818750000000) (800855190564315025523) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7135466818750000000 : Int) * 1 - (0 : Int) * 800855190564315025523) * (800855190564315025523 : Int) = (7135466818750000000 : Int) * 800855190564315025523 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P07AtanReduced - ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (7135466818750000000) (800855190564315025523) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7135466818750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800855190564315025523 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P07AtanReduced * ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P07AtanReduced * ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7135466818750000000 : Int) * 1 * (800855190564315025523 : Int) = (7135466818750000000 : Int) * 800855190564315025523 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P07AtanReduced - ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P07AtanReduced * ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7135466818750000000) (800855190564315025523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P07AtanRatio = N3.frac (7135466818750000000) (800855190564315025523) := rfl
  have hInt35 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800855190564315025523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7135466818750000000 : Int) * 800855190564315025523 = (7135466818750000000 : Int) * 800855190564315025523 := rfl
  have hBridge38 : ((q11EdgeS000G006082P07AtanReduced - ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P07AtanReduced * ((q11EdgeS000G006082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P07AtanDown_exact : rdn q11EdgeS000G006082P07AtanRatio = q11EdgeS000G006082P07AtanDown := by
  have hBridge1 : q11EdgeS000G006082P07AtanRatio = N3.frac (7135466818750000000) (800855190564315025523) := rfl
  have hInt2 : 0 < (800855190564315025523 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9796438643 : Int) * 800855190564315025523 ≤ (7135466818750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 534064164740951514711 rfl
  have hInt4 : (7135466818750000000 : Int) * 1099511627776 < ((9796438643 : Int)+1) * 800855190564315025523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266791025823363510811 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P07AtanRatio) = N3.frac (9796438643) 1099511627776 := root129_rdn_cert (9796438643 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9796438643 : Int) * 1099511627776 = (9796438643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P07AtanRatio) = q11EdgeS000G006082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P07AtanUp_exact : rup q11EdgeS000G006082P07AtanRatio = q11EdgeS000G006082P07AtanUp := by
  have hBridge1 : q11EdgeS000G006082P07AtanRatio = N3.frac (7135466818750000000) (800855190564315025523) := rfl
  have hInt2 : 0 < (800855190564315025523 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9796438644 : Int)-1) * 800855190564315025523 < (7135466818750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534064164740951514710 rfl
  have hInt4 : (7135466818750000000 : Int) * 1099511627776 ≤ (9796438644 : Int) * 800855190564315025523 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266791025823363510812 rfl
  have hBridge5 : (rup q11EdgeS000G006082P07AtanRatio) = N3.frac (9796438644) 1099511627776 := root129_rup_cert (9796438644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P07AtanUp = N3.frac (2449109661) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9796438644 : Int) * 274877906944 = (2449109661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P07AtanRatio) = q11EdgeS000G006082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P07AtanH0 : Rat := ((8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G006082P07AtanH1 : Rat := ((2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G006082P07AtanH2 : Rat := ((1224355591171450409747690878492216915808422572778034765038557897915935845213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G006082P07AtanH3 : Rat := ((144679729069410816044900879584609063827242322814639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G006082P07AtanH4 : Rat := ((13297320283870146348634895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P07AtanP1 : Rat := ((95970210086063681449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082P07AtanP2 : Rat := ((9210281223963199171474225844554946739601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082P07AtanP3 : Rat := ((883912624015475966073082062682064095937983213584181617361849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082P07AtanP4 : Rat := ((84829280224489046216004191693060120616933410902755524649774630780281780101639201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082P07AtanP5 : Rat := ((8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082P07AtanP6 : Rat := ((781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082P07AtanH6_exact : hsum (-q11EdgeS000G006082P07AtanDown ^ 2) 6 0 = q11EdgeS000G006082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge8 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (-95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P07AtanH5_exact : hsum (-q11EdgeS000G006082P07AtanDown ^ 2) 5 1 = q11EdgeS000G006082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge8 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (-95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-95970210086063681449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH6)) = q11EdgeS000G006082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P07AtanDown ^ 2) 5 0 q11EdgeS000G006082P07AtanH6 q11EdgeS000G006082P07AtanH5 q11EdgeS000G006082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2fdbee8b3c705b4 : q11EdgeS000G006082P07AtanH4 = N3.frac (13297320283870146348634895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanH4_exact : hsum (-q11EdgeS000G006082P07AtanDown ^ 2) 4 2 = q11EdgeS000G006082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge8 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (-95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P07AtanH4 = N3.frac (13297320283870146348634895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2fdbee8b3c705b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-95970210086063681449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-95970210086063681449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH5) = N3.frac (-95970210086063681449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-95970210086063681449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297320283870146348634895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH5)) = N3.frac (13297320283870146348634895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297320283870146348634895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297320283870146348634895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH5)) = q11EdgeS000G006082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P07AtanDown ^ 2) 4 1 q11EdgeS000G006082P07AtanH5 q11EdgeS000G006082P07AtanH4 q11EdgeS000G006082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99e707103f91c029 : q11EdgeS000G006082P07AtanH3 = N3.frac (144679729069410816044900879584609063827242322814639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanH3_exact : hsum (-q11EdgeS000G006082P07AtanDown ^ 2) 3 3 = q11EdgeS000G006082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge8 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (-95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P07AtanH3 = N3.frac (144679729069410816044900879584609063827242322814639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99e707103f91c029
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P07AtanH4 = N3.frac (13297320283870146348634895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2fdbee8b3c705b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-95970210086063681449 : Int) * (13297320283870146348634895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1276146621224693894845550614707874099285562855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH4) = N3.frac (-1276146621224693894845550614707874099285562855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1276146621224693894845550614707874099285562855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144679729069410816044900879584609063827242322814639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH4)) = N3.frac (144679729069410816044900879584609063827242322814639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144679729069410816044900879584609063827242322814639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144679729069410816044900879584609063827242322814639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH4)) = q11EdgeS000G006082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P07AtanDown ^ 2) 3 2 q11EdgeS000G006082P07AtanH4 q11EdgeS000G006082P07AtanH3 q11EdgeS000G006082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f680da1887d9a250 : q11EdgeS000G006082P07AtanH2 = N3.frac (1224355591171450409747690878492216915808422572778034765038557897915935845213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanH2_exact : hsum (-q11EdgeS000G006082P07AtanDown ^ 2) 2 4 = q11EdgeS000G006082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge8 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (-95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P07AtanH2 = N3.frac (1224355591171450409747690878492216915808422572778034765038557897915935845213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f680da1887d9a250
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P07AtanH3 = N3.frac (144679729069410816044900879584609063827242322814639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_99e707103f91c029
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95970210086063681449 : Int) * (144679729069410816044900879584609063827242322814639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-13884943993986130706857904525123132004753551353834587943039915969931911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH3) = N3.frac (-13884943993986130706857904525123132004753551353834587943039915969931911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-13884943993986130706857904525123132004753551353834587943039915969931911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224355591171450409747690878492216915808422572778034765038557897915935845213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH3)) = N3.frac (1224355591171450409747690878492216915808422572778034765038557897915935845213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224355591171450409747690878492216915808422572778034765038557897915935845213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224355591171450409747690878492216915808422572778034765038557897915935845213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH3)) = q11EdgeS000G006082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P07AtanDown ^ 2) 2 3 q11EdgeS000G006082P07AtanH3 q11EdgeS000G006082P07AtanH2 q11EdgeS000G006082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d299ebe150f2e9af : q11EdgeS000G006082P07AtanH1 = N3.frac (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanH1_exact : hsum (-q11EdgeS000G006082P07AtanDown ^ 2) 1 5 = q11EdgeS000G006082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge8 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (-95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P07AtanH1 = N3.frac (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d299ebe150f2e9af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P07AtanH2 = N3.frac (1224355591171450409747690878492216915808422572778034765038557897915935845213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f680da1887d9a250
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-95970210086063681449 : Int) * (1224355591171450409747690878492216915808422572778034765038557897915935845213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-117501663304770791406953725431808333005563756146193612402800862562676934540199268293132203553637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH2) = N3.frac (-117501663304770791406953725431808333005563756146193612402800862562676934540199268293132203553637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-117501663304770791406953725431808333005563756146193612402800862562676934540199268293132203553637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH2)) = N3.frac (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH2)) = q11EdgeS000G006082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P07AtanDown ^ 2) 1 4 q11EdgeS000G006082P07AtanH2 q11EdgeS000G006082P07AtanH1 q11EdgeS000G006082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29772c7ad384b899 : q11EdgeS000G006082P07AtanH0 = N3.frac (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanH0_exact : hsum (-q11EdgeS000G006082P07AtanDown ^ 2) 0 6 = q11EdgeS000G006082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge8 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (-95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P07AtanH0 = N3.frac (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29772c7ad384b899
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P07AtanH1 = N3.frac (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d299ebe150f2e9af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-95970210086063681449 : Int) * (2466947524825346374374843116900400884033118159565787755676430256172101106342099636008228078208191643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-236753472228783290799459942371269616457110366672166431378742813298471274401544809645880147084767566964802294265495930707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH1) = N3.frac (-236753472228783290799459942371269616457110366672166431378742813298471274401544809645880147084767566964802294265495930707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-236753472228783290799459942371269616457110366672166431378742813298471274401544809645880147084767566964802294265495930707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH1)) = N3.frac (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P07AtanDown ^ 2)) * q11EdgeS000G006082P07AtanH1)) = q11EdgeS000G006082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P07AtanDown ^ 2) 0 5 q11EdgeS000G006082P07AtanH1 q11EdgeS000G006082P07AtanH0 q11EdgeS000G006082P07AtanH1_exact hBridge33
theorem q11EdgeS000G006082P07AtanP0_exact : (q11EdgeS000G006082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4aca4dbe60c57687 : q11EdgeS000G006082P07AtanP1 = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanP1_exact : (q11EdgeS000G006082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P07AtanP1 = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4aca4dbe60c57687
  have hBridge2 : q11EdgeS000G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge10 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (95970210086063681449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07AtanP0 * (q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95970210086063681449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (95970210086063681449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P07AtanP0 * (q11EdgeS000G006082P07AtanDown ^ 2)) = q11EdgeS000G006082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07AtanDown ^ 2) 0 q11EdgeS000G006082P07AtanP0 q11EdgeS000G006082P07AtanP1 q11EdgeS000G006082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0ffdd9736c78b51 : q11EdgeS000G006082P07AtanP2 = N3.frac (9210281223963199171474225844554946739601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanP2_exact : (q11EdgeS000G006082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P07AtanP2 = N3.frac (9210281223963199171474225844554946739601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0ffdd9736c78b51
  have hBridge2 : q11EdgeS000G006082P07AtanP1 = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4aca4dbe60c57687
  have hBridge3 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge10 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95970210086063681449 : Int) * (95970210086063681449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9210281223963199171474225844554946739601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07AtanP1 * (q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (9210281223963199171474225844554946739601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9210281223963199171474225844554946739601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9210281223963199171474225844554946739601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P07AtanP1 * (q11EdgeS000G006082P07AtanDown ^ 2)) = q11EdgeS000G006082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07AtanDown ^ 2) 1 q11EdgeS000G006082P07AtanP1 q11EdgeS000G006082P07AtanP2 q11EdgeS000G006082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa358e13a2f9de3e : q11EdgeS000G006082P07AtanP3 = N3.frac (883912624015475966073082062682064095937983213584181617361849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanP3_exact : (q11EdgeS000G006082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P07AtanP3 = N3.frac (883912624015475966073082062682064095937983213584181617361849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa358e13a2f9de3e
  have hBridge2 : q11EdgeS000G006082P07AtanP2 = N3.frac (9210281223963199171474225844554946739601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0ffdd9736c78b51
  have hBridge3 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge10 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9210281223963199171474225844554946739601 : Int) * (95970210086063681449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (883912624015475966073082062682064095937983213584181617361849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07AtanP2 * (q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (883912624015475966073082062682064095937983213584181617361849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (883912624015475966073082062682064095937983213584181617361849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (883912624015475966073082062682064095937983213584181617361849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P07AtanP2 * (q11EdgeS000G006082P07AtanDown ^ 2)) = q11EdgeS000G006082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07AtanDown ^ 2) 2 q11EdgeS000G006082P07AtanP2 q11EdgeS000G006082P07AtanP3 q11EdgeS000G006082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f8c5bb4641ff2c8 : q11EdgeS000G006082P07AtanP4 = N3.frac (84829280224489046216004191693060120616933410902755524649774630780281780101639201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanP4_exact : (q11EdgeS000G006082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P07AtanP4 = N3.frac (84829280224489046216004191693060120616933410902755524649774630780281780101639201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f8c5bb4641ff2c8
  have hBridge2 : q11EdgeS000G006082P07AtanP3 = N3.frac (883912624015475966073082062682064095937983213584181617361849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa358e13a2f9de3e
  have hBridge3 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge10 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (883912624015475966073082062682064095937983213584181617361849 : Int) * (95970210086063681449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (84829280224489046216004191693060120616933410902755524649774630780281780101639201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07AtanP3 * (q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (84829280224489046216004191693060120616933410902755524649774630780281780101639201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84829280224489046216004191693060120616933410902755524649774630780281780101639201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (84829280224489046216004191693060120616933410902755524649774630780281780101639201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P07AtanP3 * (q11EdgeS000G006082P07AtanDown ^ 2)) = q11EdgeS000G006082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07AtanDown ^ 2) 3 q11EdgeS000G006082P07AtanP3 q11EdgeS000G006082P07AtanP4 q11EdgeS000G006082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da7c97ac34ec277a : q11EdgeS000G006082P07AtanP5 = N3.frac (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanP5_exact : (q11EdgeS000G006082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P07AtanP5 = N3.frac (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da7c97ac34ec277a
  have hBridge2 : q11EdgeS000G006082P07AtanP4 = N3.frac (84829280224489046216004191693060120616933410902755524649774630780281780101639201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f8c5bb4641ff2c8
  have hBridge3 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge10 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84829280224489046216004191693060120616933410902755524649774630780281780101639201 : Int) * (95970210086063681449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07AtanP4 * (q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P07AtanP4 * (q11EdgeS000G006082P07AtanDown ^ 2)) = q11EdgeS000G006082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07AtanDown ^ 2) 4 q11EdgeS000G006082P07AtanP4 q11EdgeS000G006082P07AtanP5 q11EdgeS000G006082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d9a0cc7b606521a7 : q11EdgeS000G006082P07AtanP6 = N3.frac (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanP6_exact : (q11EdgeS000G006082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P07AtanP6 = N3.frac (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d9a0cc7b606521a7
  have hBridge2 : q11EdgeS000G006082P07AtanP5 = N3.frac (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da7c97ac34ec277a
  have hBridge3 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9796438643 : Int) * (9796438643 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95970210086063681449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P07AtanDown ^ 2) = (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanDown) := pow_two q11EdgeS000G006082P07AtanDown
  have hBridge10 : (q11EdgeS000G006082P07AtanDown ^ 2) = N3.frac (95970210086063681449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8141083844593781058838008119987258917752687205135011710478822758439177408643896897328353037594882249 : Int) * (95970210086063681449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P07AtanP5 * (q11EdgeS000G006082P07AtanDown ^ 2)) = N3.frac (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P07AtanP5 * (q11EdgeS000G006082P07AtanDown ^ 2)) = q11EdgeS000G006082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P07AtanDown ^ 2) 5 q11EdgeS000G006082P07AtanP5 q11EdgeS000G006082P07AtanP6 q11EdgeS000G006082P07AtanP5_exact hBridge19
def q11EdgeS000G006082P07AtanSeries : QI := ⟨((1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Rat) / (45045 * 2 ^ 520)), ((1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P07AtanShifted : QI := ⟨((1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Rat) / (45045 * 2 ^ 520)), ((1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P07AtanPositive : QI := ⟨((4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G006082P07AtanValue : QI := ⟨((1717312646751 : Rat) / 1099511627776), ((1717312646753 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_acc16ef3abe8e5c3 : q11EdgeS000G006082P07AtanSeries.lo = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28e880a1ac79426f : q11EdgeS000G006082P07AtanSeries.hi = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanSeries_exact : atser q11EdgeS000G006082P07AtanRatio = q11EdgeS000G006082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P07AtanRatio q11EdgeS000G006082P07AtanDown q11EdgeS000G006082P07AtanUp q11EdgeS000G006082P07AtanH0 q11EdgeS000G006082P07AtanP6 q11EdgeS000G006082P07AtanSeries
    q11EdgeS000G006082P07AtanDown_exact q11EdgeS000G006082P07AtanUp_exact q11EdgeS000G006082P07AtanH0_exact q11EdgeS000G006082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P07AtanDown = N3.frac (9796438643) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P07AtanUp = N3.frac (2449109661) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G006082P07AtanH0 = N3.frac (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29772c7ad384b899
  have hBridge7 : q11EdgeS000G006082P07AtanP6 = N3.frac (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d9a0cc7b606521a7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (9796438643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9796438643 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9796438643 : Int) * (8947259074098909479866960471048064874935973461786587305526855927600045539013953194582075268968592818358439688591304568617133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (87651274542434957232727722057528745451193732571868607698956538883434696366956055191597140400058541439098898390500742309783326793070519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanH0) = N3.frac (87651274542434957232727722057528745451193732571868607698956538883434696366956055191597140400058541439098898390500742309783326793070519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9796438643 : Int) * (781301526893924179561425389111166692593356940577271914793589585567721145277651441394076121621785579345179756990600698801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7653972469898542594567618474049944810136063817763441313602524384737978521046201544757577109139228080157261607164070073516920167043 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanP6) = N3.frac (7653972469898542594567618474049944810136063817763441313602524384737978521046201544757577109139228080157261607164070073516920167043) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7653972469898542594567618474049944810136063817763441313602524384737978521046201544757577109139228080157261607164070073516920167043 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7653972469898542594567618474049944810136063817763441313602524384737978521046201544757577109139228080157261607164070073516920167043 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanP6) / (13 : Rat)) = N3.frac (7653972469898542594567618474049944810136063817763441313602524384737978521046201544757577109139228080157261607164070073516920167043) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((87651274542434957232727722057528745451193732571868607698956538883434696366956055191597140400058541439098898390500742309783326793070519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7653972469898542594567618474049944810136063817763441313602524384737978521046201544757577109139228080157261607164070073516920167043 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanH0) - ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanP6) / (13 : Rat))) = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((87651274542434957232727722057528745451193732571868607698956538883434696366956055191597140400058541439098898390500742309783326793070519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7653972469898542594567618474049944810136063817763441313602524384737978521046201544757577109139228080157261607164070073516920167043 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1377530555914240798989965659553663637577289556924341487240885259547012987311181780582035022606116631454600389490173556645627735177827934085250781512009125533467 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanH0) + ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanP6) / (13 : Rat))) = N3.frac (1377530555914240798989965659553663637577289556924341487240885259547012987311181780582035022606116631454600389490173556645627735177827934085250781512009125533467) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2449109661 : Int) * 1099511627776 - (9796438643 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082P07AtanUp - q11EdgeS000G006082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1377530555914240798989965659553663637577289556924341487240885259547012987311181780582035022606116631454600389490173556645627735177827934085250781512009125533467 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanH0) + ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P07AtanUp - q11EdgeS000G006082P07AtanDown)) = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P07AtanSeries.lo = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acc16ef3abe8e5c3
  have hBridge52 : q11EdgeS000G006082P07AtanSeries.hi = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28e880a1ac79426f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanH0) - ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanP6) / (13 : Rat))) = q11EdgeS000G006082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanH0) + ((q11EdgeS000G006082P07AtanDown * q11EdgeS000G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P07AtanUp - q11EdgeS000G006082P07AtanDown)) = q11EdgeS000G006082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e8c3fe9e715f0137 : q11EdgeS000G006082P07AtanShifted.lo = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b7b38dbeeea7bdd : q11EdgeS000G006082P07AtanShifted.hi = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanShifted_exact : atanS q11EdgeS000G006082P07AtanReduced = q11EdgeS000G006082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P07AtanReduced q11EdgeS000G006082P07AtanRatio q11EdgeS000G006082P07AtanIndex q11EdgeS000G006082P07AtanSeries q11EdgeS000G006082P07AtanShifted
    q11EdgeS000G006082P07AtanIndex_exact q11EdgeS000G006082P07AtanRatio_exact q11EdgeS000G006082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P07AtanSeries.lo = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acc16ef3abe8e5c3
  have hBridge5 : q11EdgeS000G006082P07AtanSeries.hi = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28e880a1ac79426f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P07AtanSeries.lo) = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P07AtanSeries.hi) = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P07AtanShifted.lo = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8c3fe9e715f0137
  have hBridge17 : q11EdgeS000G006082P07AtanShifted.hi = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b7b38dbeeea7bdd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P07AtanSeries.lo) = q11EdgeS000G006082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P07AtanSeries.hi) = q11EdgeS000G006082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8b0976667dd9dd89 : q11EdgeS000G006082P07AtanPositive.lo = N3.frac (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d29e65c0c5ba5351 : q11EdgeS000G006082P07AtanPositive.hi = N3.frac (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P07AtanPositive_exact : atanP q11EdgeS000G006082P07AtanMagnitude = q11EdgeS000G006082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P07AtanMagnitude q11EdgeS000G006082P07AtanReduced q11EdgeS000G006082P07AtanShifted q11EdgeS000G006082P07AtanPositive
    q11EdgeS000G006082P07AtanReduced_exact q11EdgeS000G006082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P07AtanMagnitude = N3.frac (800855190564315025523) (7135466818750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7135466818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7135466818749999999 rfl
  have hInt7 : (1 : Int) * 7135466818750000000 < (800855190564315025523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793719723745565025522 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P07AtanShifted.lo = N3.frac (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8c3fe9e715f0137
  have hBridge24 : q11EdgeS000G006082P07AtanShifted.hi = N3.frac (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b7b38dbeeea7bdd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1377530556054859962438949529616247684793322733166787090577228885037463712557506650557171364964435819867095385331067960757991496506153388149724322323630966511387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P07AtanShifted.hi) = N3.frac (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1377530555914240798989965606511634421180389376570745462074767725304090730210533477316541036371925480604423684320164190310777139688004996438245172039752367925477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P07AtanShifted.lo) = N3.frac (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P07AtanPositive.lo = N3.frac (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b0976667dd9dd89
  have hBridge46 : q11EdgeS000G006082P07AtanPositive.hi = N3.frac (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d29e65c0c5ba5351
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P07AtanShifted.hi) = q11EdgeS000G006082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P07AtanShifted.lo) = q11EdgeS000G006082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P07AtanValue_exact : atanI q11EdgeS000G006082P07AtanArgument = q11EdgeS000G006082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P07AtanArgument q11EdgeS000G006082P07AtanMagnitude q11EdgeS000G006082P07AtanPositive q11EdgeS000G006082P07AtanValue
    q11EdgeS000G006082P07AtanMagnitude_exact q11EdgeS000G006082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P07AtanArgument = N3.frac (800855190564315025523) (7135466818750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7135466818750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7135466818749999999 rfl
  have hInt7 : (0 : Int) * 7135466818750000000 ≤ (800855190564315025523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800855190564315025523 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P07AtanPositive.lo = N3.frac (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b0976667dd9dd89
  have hBridge10 : q11EdgeS000G006082P07AtanPositive.hi = N3.frac (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d29e65c0c5ba5351
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717312646751 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1701055924768580058567585048812003108715570318060931272766431072279789942250319083881967549965611834242033680976834998733846514947277613229935049104297703360112748749737951232 rfl
  have hInt13 : (4606000285464612585563552970689957291392117437169037840520098944181312529337048922544480219596655559060246296112903215455723068271501293727612841143395432857334164274798343057 : Int) * 1099511627776 < ((1717312646751 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1247941673885054152127297549059980967516402501219265796079066121238016994930652222612370476210795220935200132753683869238357311474910537371808621400971135039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P07AtanPositive.lo) = N3.frac (1717312646751) 1099511627776 := root129_rdn_cert (1717312646751 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717312646753 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1701055940980866920955424086159979745301820658375509000005346824553060628612709431779805643324804626692969600080935952619533945936201999947136344774723233465878453218101428223 rfl
  have hInt17 : (4606000285467294683269814528261484229833228671077359126190993861525801836030362658306850563955726887822917260326177061538784193791916056793660214918066924273068521970586405999 : Int) * 1099511627776 ≤ (1717312646753 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1247941657672767289739458511712004330930152160904688068840150368964746308568261874714532382851602428484264213649582915352669880485986150654607325730545604934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G006082P07AtanPositive.hi) = N3.frac (1717312646753) 1099511627776 := root129_rup_cert (1717312646753 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P07AtanValue.lo = N3.frac (1717312646751) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082P07AtanValue.hi = N3.frac (1717312646753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717312646751 : Int) * 1099511627776 = (1717312646751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P07AtanPositive.lo) = q11EdgeS000G006082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717312646753 : Int) * 1099511627776 = (1717312646753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P07AtanPositive.hi) = q11EdgeS000G006082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P07 : EV := ⟨⟨((-1039925139959 : Rat) / 1099511627776), ((-259981284989 : Rat) / 274877906944)⟩, ⟨((136308287873 : Rat) / 549755813888), ((545233151495 : Rat) / 2199023255552)⟩, ⟨((1717312646751 : Rat) / 1099511627776), ((1717312646753 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082P07AtU_exact : edge q11EdgeS000G006082P07U q11EdgeS000G006082Y = q11EdgeS000G006082P07 := by
  refine q11Edge082_exact q11EdgeS000G006082P07U q11EdgeS000G006082Y q11EdgeS000G006082P07LogArgument q11EdgeS000G006082P07AtanArgument q11EdgeS000G006082P07LogValue q11EdgeS000G006082P07AtanValue q11EdgeS000G006082P07
    q11EdgeS000G006082P07LogArgument_exact q11EdgeS000G006082P07AtanArgument_exact q11EdgeS000G006082P07LogValue_exact q11EdgeS000G006082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P07U = N3.frac (800855190564315025523) (625015534375537150625) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (625015534375537150625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625015534375537150624 rfl
  have hInt18 : (0 : Int) * 625015534375537150625 ≤ (800855190564315025523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800855190564315025523 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P07LogValue.lo = N3.frac (136308287873) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G006082P07LogValue.hi = N3.frac (545233151495) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136308287873 : Int) * (549755813888 : Int) = (136308287873 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.lo) = N3.frac (136308287873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545233151495 : Int) * (2199023255552 : Int) = (545233151495 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.hi) = N3.frac (545233151495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P07AtanValue.lo = N3.frac (1717312646751) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082P07AtanValue.hi = N3.frac (1717312646753) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136308287873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413447526015 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413447526015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68721184758653333615805464576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800855190564315025523 : Int) * (-413447526015 : Int) * (68721184758653333615805464576000 : Int) = (-66222319447017483809115186296169 : Int) * 625015534375537150625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.lo) - (1 : Rat))) = N3.frac (-66222319447017483809115186296169) (68721184758653333615805464576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (660780622679358977075052544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1717312646751 : Int) * (660780622679358977075052544 : Int) = (11782526354145673551328125 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.lo) = N3.frac (11782526354145673551328125) (660780622679358977075052544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68721184758653333615805464576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (660780622679358977075052544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68721184758653333615805464576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-66222319447017483809115186296169 : Int) * 660780622679358977075052544 + (11782526354145673551328125 : Int) * 68721184758653333615805464576000) * (68721184758653333615805464576000 : Int) = (-64996936706186333759777061296169 : Int) * 68721184758653333615805464576000 * 660780622679358977075052544 := rfl
  have hBridge57 : ((q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.lo)) = N3.frac (-64996936706186333759777061296169) (68721184758653333615805464576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545233151495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653790104057 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653790104057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625015534375537150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (105724899628697436332008407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800855190564315025523 : Int) * (-1653790104057 : Int) * (105724899628697436332008407040000 : Int) = (-101880491456765162354662367757447 : Int) * 625015534375537150625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.hi) - (1 : Rat))) = N3.frac (-101880491456765162354662367757447) (105724899628697436332008407040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1717312646753 : Int) * (8590148094831666701975683072 : Int) = (153172842604072142837734375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.hi) = N3.frac (153172842604072142837734375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (105724899628697436332008407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374423695173066672316109291520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101880491456765162354662367757447 : Int) * 8590148094831666701975683072 + (153172842604072142837734375 : Int) * 105724899628697436332008407040000) * (1374423695173066672316109291520000 : Int) = (-1299938734121295567756573280846811 : Int) * 105724899628697436332008407040000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.hi)) = N3.frac (-1299938734121295567756573280846811) (1374423695173066672316109291520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68721184758653333615805464576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1039925139959 : Int) * 68721184758653333615805464576000 ≤ (-64996936706186333759777061296169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18285915400318463097310969593856 rfl
  have hInt80 : (-64996936706186333759777061296169 : Int) * 1099511627776 < ((-1039925139959 : Int)+1) * 68721184758653333615805464576000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50435269358334870518494494982143 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.lo))) = N3.frac (-1039925139959) 1099511627776 := root129_rdn_cert (-1039925139959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374423695173066672316109291520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1039925139956 : Int)-1) * 1374423695173066672316109291520000 < (-1299938734121295567756573280846811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289901815178223781938146956017663 rfl
  have hInt84 : (-1299938734121295567756573280846811 : Int) * 1099511627776 ≤ (-1039925139956 : Int) * 1374423695173066672316109291520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1084521879994842890377962335502336 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.hi))) = N3.frac (-1039925139956) 1099511627776 := root129_rup_cert (-1039925139956 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P07.g.lo = N3.frac (-1039925139959) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1039925139959 : Int) * 1099511627776 = (-1039925139959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.lo))) = q11EdgeS000G006082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P07.g.hi = N3.frac (-259981284989) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1039925139956 : Int) * 274877906944 = (-259981284989 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P07AtanValue.hi))) = q11EdgeS000G006082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P07.l.lo = N3.frac (136308287873) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136308287873 : Int) * 549755813888 = (136308287873 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.lo) = q11EdgeS000G006082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P07.l.hi = N3.frac (545233151495) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545233151495 : Int) * 2199023255552 = (545233151495 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P07LogValue.hi) = q11EdgeS000G006082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P07.a.lo = N3.frac (1717312646751) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717312646751 : Int) * 1099511627776 = (1717312646751 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082P07AtanValue.lo = q11EdgeS000G006082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P07.a.hi = N3.frac (1717312646753) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717312646753 : Int) * 1099511627776 = (1717312646753 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082P07AtanValue.hi = q11EdgeS000G006082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P07_exact : edge (q11EdgeS000G006082X - pinnedEdge 7) q11EdgeS000G006082Y = q11EdgeS000G006082P07 := by
  rw [q11EdgeS000G006082P07U_exact]
  exact q11EdgeS000G006082P07AtU_exact

end Li2Lean.P0.Q11Data
end
