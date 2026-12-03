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
def q11EdgeS003G011082E0U : Rat := ((46964924777471382361 : Rat) / 19764773452254445000)
def q11EdgeS003G011082E0LogArgument : Rat := ((2229622525290411292427627143324261934321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082E0AtanArgument : Rat := ((46964924777471382361 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082E0U_exact : q11EdgeS003G011082X = q11EdgeS003G011082E0U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082E0U = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46964924777471382361 : Int) * 19764773452254445000 = (46964924777471382361 : Int) * 19764773452254445000 := rfl
  have hBridge6 : q11EdgeS003G011082X = q11EdgeS003G011082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G011082E0LogArgument_exact : q11EdgeS003G011082E0U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082E0LogArgument := by
  have hBridge1 : q11EdgeS003G011082E0U = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46964924777471382361 : Int) * (46964924777471382361 : Int) * (390646269618942091866053022258025000000 : Int) = (2205704159353545373980361518324261934321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082E0U * q11EdgeS003G011082E0U) = N3.frac (2205704159353545373980361518324261934321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0U ^ 2) = (q11EdgeS003G011082E0U * q11EdgeS003G011082E0U) := pow_two q11EdgeS003G011082E0U
  have hBridge8 : (q11EdgeS003G011082E0U ^ 2) = N3.frac (2205704159353545373980361518324261934321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2205704159353545373980361518324261934321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (2229622525290411292427627143324261934321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082E0U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (2229622525290411292427627143324261934321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082E0LogArgument = N3.frac (2229622525290411292427627143324261934321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2229622525290411292427627143324261934321 : Int) * 390646269618942091866053022258025000000 = (2229622525290411292427627143324261934321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082E0U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082E0AtanArgument_exact : q11EdgeS003G011082E0U / q11EdgeS003G011082Y = q11EdgeS003G011082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G011082E0U = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46964924777471382361 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (46964924777471382361 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082E0U / q11EdgeS003G011082Y) = N3.frac (46964924777471382361) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082E0AtanArgument = N3.frac (46964924777471382361) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46964924777471382361 : Int) * 4890640646875000000 = (46964924777471382361 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082E0U / q11EdgeS003G011082Y) = q11EdgeS003G011082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082E0LogK : Int := 3
def q11EdgeS003G011082E0LogDown : Rat := ((784435972759 : Rat) / 1099511627776)
def q11EdgeS003G011082E0LogUp : Rat := ((98054496595 : Rat) / 137438953472)
def q11EdgeS003G011082E0LogY : Rat := ((-315075655017 : Rat) / 1883947600535)
theorem q11EdgeS003G011082E0LogK_exact : logRed q11EdgeS003G011082E0LogArgument = q11EdgeS003G011082E0LogK := by
  have hBridge1 : q11EdgeS003G011082E0LogArgument = N3.frac (2229622525290411292427627143324261934321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (84439949184256799332699607378873920081 : Int) * 2229622525290411292427627143324261934321 + (-481942942701705098931433812813340157881 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082E0LogArgument.num = (2229622525290411292427627143324261934321 : Int) ∧ q11EdgeS003G011082E0LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (84439949184256799332699607378873920081) (-481942942701705098931433812813340157881) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2229622525290411292427627143324261934321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2229622525290411292427627143324261934321 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2229622525290411292427627143324261934321 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562585078475768367464212089032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2229622525290411292427627143324261934321 : Int) * 1 * (1562585078475768367464212089032100000000 : Int) = (2229622525290411292427627143324261934321 : Int) * 390646269618942091866053022258025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082E0LogArgument / pow2z (2 : Int)) = N3.frac (2229622525290411292427627143324261934321) (1562585078475768367464212089032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1562585078475768367464212089032100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562585078475768367464212089032099999999 rfl
  have hInt41 : (4 : Int) * 1562585078475768367464212089032100000000 < (2229622525290411292427627143324261934321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438527261968160407426033073844385802962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G011082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G011082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2229622525290411292427627143324261934321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G011082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G011082E0LogDown_exact : rdn (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK) = q11EdgeS003G011082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogArgument = N3.frac (2229622525290411292427627143324261934321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125170156951536734928424178064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2229622525290411292427627143324261934321 : Int) * 1 * (3125170156951536734928424178064200000000 : Int) = (2229622525290411292427627143324261934321 : Int) * 390646269618942091866053022258025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK) = N3.frac (2229622525290411292427627143324261934321) (3125170156951536734928424178064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125170156951536734928424178064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (784435972759 : Int) * 3125170156951536734928424178064200000000 ≤ (2229622525290411292427627143324261934321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2420422578131110670894334645949311300096 rfl
  have hInt18 : (2229622525290411292427627143324261934321 : Int) * 1099511627776 < ((784435972759 : Int)+1) * 3125170156951536734928424178064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704747578820426064034089532114888699903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK)) = N3.frac (784435972759) 1099511627776 := root129_rdn_cert (784435972759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082E0LogDown = N3.frac (784435972759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (784435972759 : Int) * 1099511627776 = (784435972759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK)) = q11EdgeS003G011082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082E0LogUp_exact : rup (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK) = q11EdgeS003G011082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogArgument = N3.frac (2229622525290411292427627143324261934321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125170156951536734928424178064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2229622525290411292427627143324261934321 : Int) * 1 * (3125170156951536734928424178064200000000 : Int) = (2229622525290411292427627143324261934321 : Int) * 390646269618942091866053022258025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK) = N3.frac (2229622525290411292427627143324261934321) (3125170156951536734928424178064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125170156951536734928424178064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((784435972760 : Int)-1) * 3125170156951536734928424178064200000000 < (2229622525290411292427627143324261934321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2420422578131110670894334645949311300095 rfl
  have hInt18 : (2229622525290411292427627143324261934321 : Int) * 1099511627776 ≤ (784435972760 : Int) * 3125170156951536734928424178064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 704747578820426064034089532114888699904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK)) = N3.frac (784435972760) 1099511627776 := root129_rup_cert (784435972760 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082E0LogUp = N3.frac (98054496595) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (784435972760 : Int) * 137438953472 = (98054496595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082E0LogArgument / pow2z q11EdgeS003G011082E0LogK)) = q11EdgeS003G011082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082E0LogY_exact : logCoordinate q11EdgeS003G011082E0LogDown = q11EdgeS003G011082E0LogY := by
  have hBridge1 : q11EdgeS003G011082E0LogDown = N3.frac (784435972759) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((784435972759 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-315075655017 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082E0LogDown - (1 : Rat)) = N3.frac (-315075655017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((784435972759 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1883947600535 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082E0LogDown + (1 : Rat)) = N3.frac (1883947600535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-315075655017 : Int) * 1099511627776 * (1883947600535 : Int) = (-315075655017 : Int) * 1099511627776 * (1883947600535 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082E0LogDown - (1 : Rat)) / (q11EdgeS003G011082E0LogDown + (1 : Rat))) = N3.frac (-315075655017) (1883947600535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082E0LogDown = ((q11EdgeS003G011082E0LogDown - (1 : Rat)) / (q11EdgeS003G011082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082E0LogDown = N3.frac (-315075655017) (1883947600535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt23 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-315075655017 : Int) * 1883947600535 = (-315075655017 : Int) * 1883947600535 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082E0LogDown = q11EdgeS003G011082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082E0LogH0 : Rat := ((6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724 : Rat) / 6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875)
def q11EdgeS003G011082E0LogH1 : Rat := ((1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123 : Rat) / 5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625)
def q11EdgeS003G011082E0LogH2 : Rat := ((100372764757521368334149872661981812842970291117127337988657947868619597344 : Rat) / 491819338125133646540213575323554934313093885919164548637603667626724046875)
def q11EdgeS003G011082E0LogH3 : Rat := ((20236155280082036028152595867571719328694613547121 : Rat) / 138569599705000242680981566082711602805508572256875)
def q11EdgeS003G011082E0LogH4 : Rat := ((39935298192636947630581076 : Rat) / 351376597594596809296336275)
def q11EdgeS003G011082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082E0LogP1 : Rat := ((99272668384391597270289 : Rat) / 3549258561561583932286225)
def q11EdgeS003G011082E0LogP2 : Rat := ((9855062688157382983363112374108049796122143521 : Rat) / 12597236336818203880089233280246509345955324750625)
def q11EdgeS003G011082E0LogP3 : Rat := ((978338370148838700555900249396462309101988233380789854444451087147569 : Rat) / 44710848920466695140019415938504994028463080538105868057963969784247640625)
def q11EdgeS003G011082E0LogP4 : Rat := ((97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441 : Rat) / 158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625)
def q11EdgeS003G011082E0LogP5 : Rat := ((9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449 : Rat) / 563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625)
def q11EdgeS003G011082E0LogP6 : Rat := ((957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761 : Rat) / 1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625)
theorem q11EdgeS003G011082E0LogH6_exact : hsum (q11EdgeS003G011082E0LogY ^ 2) 6 0 = q11EdgeS003G011082E0LogH6 := by
  have hBridge1 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt2 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge6 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge8 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082E0LogH5_exact : hsum (q11EdgeS003G011082E0LogY ^ 2) 5 1 = q11EdgeS003G011082E0LogH5 := by
  have hBridge1 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt2 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge6 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge8 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99272668384391597270289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3549258561561583932286225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH6)) = q11EdgeS003G011082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 5 0 q11EdgeS003G011082E0LogH6 q11EdgeS003G011082E0LogH5 q11EdgeS003G011082E0LogH6_exact hBridge32
theorem q11EdgeS003G011082E0LogH4_exact : hsum (q11EdgeS003G011082E0LogY ^ 2) 4 2 = q11EdgeS003G011082E0LogH4 := by
  have hBridge1 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt2 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge6 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge8 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogH4 = N3.frac (39935298192636947630581076) (351376597594596809296336275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39041844177177423255148475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99272668384391597270289 : Int) * (1 : Int) * (39041844177177423255148475 : Int) = (99272668384391597270289 : Int) * 3549258561561583932286225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH5) = N3.frac (99272668384391597270289) (39041844177177423255148475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39041844177177423255148475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351376597594596809296336275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39041844177177423255148475 + (99272668384391597270289 : Int) * 9) * (351376597594596809296336275 : Int) = (39935298192636947630581076 : Int) * 9 * 39041844177177423255148475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH5)) = N3.frac (39935298192636947630581076) (351376597594596809296336275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351376597594596809296336275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351376597594596809296336275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39935298192636947630581076 : Int) * 351376597594596809296336275 = (39935298192636947630581076 : Int) * 351376597594596809296336275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH5)) = q11EdgeS003G011082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 4 1 q11EdgeS003G011082E0LogH5 q11EdgeS003G011082E0LogH4 q11EdgeS003G011082E0LogH5_exact hBridge32
theorem q11EdgeS003G011082E0LogH3_exact : hsum (q11EdgeS003G011082E0LogY ^ 2) 3 3 = q11EdgeS003G011082E0LogH3 := by
  have hBridge1 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt2 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge6 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge8 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogH3 = N3.frac (20236155280082036028152595867571719328694613547121) (138569599705000242680981566082711602805508572256875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E0LogH4 = N3.frac (39935298192636947630581076) (351376597594596809296336275) := rfl
  have hInt19 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351376597594596809296336275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138569599705000242680981566082711602805508572256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99272668384391597270289 : Int) * (39935298192636947630581076 : Int) * (138569599705000242680981566082711602805508572256875 : Int) = (440498179367715645155229284327204642193388938996 : Int) * 3549258561561583932286225 * 351376597594596809296336275 := rfl
  have hBridge23 : ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH4) = N3.frac (440498179367715645155229284327204642193388938996) (138569599705000242680981566082711602805508572256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138569599705000242680981566082711602805508572256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138569599705000242680981566082711602805508572256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138569599705000242680981566082711602805508572256875 + (440498179367715645155229284327204642193388938996 : Int) * 7) * (138569599705000242680981566082711602805508572256875 : Int) = (20236155280082036028152595867571719328694613547121 : Int) * 7 * 138569599705000242680981566082711602805508572256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH4)) = N3.frac (20236155280082036028152595867571719328694613547121) (138569599705000242680981566082711602805508572256875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138569599705000242680981566082711602805508572256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138569599705000242680981566082711602805508572256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20236155280082036028152595867571719328694613547121 : Int) * 138569599705000242680981566082711602805508572256875 = (20236155280082036028152595867571719328694613547121 : Int) * 138569599705000242680981566082711602805508572256875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH4)) = q11EdgeS003G011082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 3 2 q11EdgeS003G011082E0LogH4 q11EdgeS003G011082E0LogH3 q11EdgeS003G011082E0LogH4_exact hBridge32
theorem q11EdgeS003G011082E0LogH2_exact : hsum (q11EdgeS003G011082E0LogY ^ 2) 2 4 = q11EdgeS003G011082E0LogH2 := by
  have hBridge1 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt2 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge6 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge8 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogH2 = N3.frac (100372764757521368334149872661981812842970291117127337988657947868619597344) (491819338125133646540213575323554934313093885919164548637603667626724046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E0LogH3 = N3.frac (20236155280082036028152595867571719328694613547121) (138569599705000242680981566082711602805508572256875) := rfl
  have hInt19 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138569599705000242680981566082711602805508572256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99272668384391597270289 : Int) * (20236155280082036028152595867571719328694613547121 : Int) * (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) = (2008897132494639026107157597270825980351513933294428261137214343274787969 : Int) * 3549258561561583932286225 * 138569599705000242680981566082711602805508572256875 := rfl
  have hBridge23 : ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH3) = N3.frac (2008897132494639026107157597270825980351513933294428261137214343274787969) (491819338125133646540213575323554934313093885919164548637603667626724046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491819338125133646540213575323554934313093885919164548637603667626724046875 + (2008897132494639026107157597270825980351513933294428261137214343274787969 : Int) * 5) * (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) = (100372764757521368334149872661981812842970291117127337988657947868619597344 : Int) * 5 * 491819338125133646540213575323554934313093885919164548637603667626724046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH3)) = N3.frac (100372764757521368334149872661981812842970291117127337988657947868619597344) (491819338125133646540213575323554934313093885919164548637603667626724046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100372764757521368334149872661981812842970291117127337988657947868619597344 : Int) * 491819338125133646540213575323554934313093885919164548637603667626724046875 = (100372764757521368334149872661981812842970291117127337988657947868619597344 : Int) * 491819338125133646540213575323554934313093885919164548637603667626724046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH3)) = q11EdgeS003G011082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 2 3 q11EdgeS003G011082E0LogH3 q11EdgeS003G011082E0LogH2 q11EdgeS003G011082E0LogH3_exact hBridge32
theorem q11EdgeS003G011082E0LogH1_exact : hsum (q11EdgeS003G011082E0LogY ^ 2) 1 5 = q11EdgeS003G011082E0LogH1 := by
  have hBridge1 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt2 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge6 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge8 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogH1 = N3.frac (1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123) (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E0LogH2 = N3.frac (100372764757521368334149872661981812842970291117127337988657947868619597344) (491819338125133646540213575323554934313093885919164548637603667626724046875) := rfl
  have hInt19 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491819338125133646540213575323554934313093885919164548637603667626724046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1745593996582182122130722114289963409295493911821885622833124862725272459412893955164473902816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99272668384391597270289 : Int) * (100372764757521368334149872661981812842970291117127337988657947868619597344 : Int) * (1745593996582182122130722114289963409295493911821885622833124862725272459412893955164473902816796875 : Int) = (9964272190597966669120384120149989043953190999532793975452916741899008431002395072018440714512416 : Int) * 3549258561561583932286225 * 491819338125133646540213575323554934313093885919164548637603667626724046875 := rfl
  have hBridge23 : ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH2) = N3.frac (9964272190597966669120384120149989043953190999532793975452916741899008431002395072018440714512416) (1745593996582182122130722114289963409295493911821885622833124862725272459412893955164473902816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1745593996582182122130722114289963409295493911821885622833124862725272459412893955164473902816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1745593996582182122130722114289963409295493911821885622833124862725272459412893955164473902816796875 + (9964272190597966669120384120149989043953190999532793975452916741899008431002395072018440714512416 : Int) * 3) * (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 : Int) = (1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123 : Int) * 3 * 1745593996582182122130722114289963409295493911821885622833124862725272459412893955164473902816796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH2)) = N3.frac (1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123) (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123 : Int) * 5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 = (1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123 : Int) * 5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH2)) = q11EdgeS003G011082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 1 4 q11EdgeS003G011082E0LogH2 q11EdgeS003G011082E0LogH1 q11EdgeS003G011082E0LogH2_exact hBridge32
theorem q11EdgeS003G011082E0LogH0_exact : hsum (q11EdgeS003G011082E0LogY ^ 2) 0 6 = q11EdgeS003G011082E0LogH0 := by
  have hBridge1 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt2 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge6 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge8 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082E0LogH0 = N3.frac (6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724) (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082E0LogH1 = N3.frac (1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123) (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625) := rfl
  have hInt19 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99272668384391597270289 : Int) * (1775486813153976022138083266650413376427353484820484004759483612950969484705901140380529224960334123 : Int) * (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) = (58752437874364968855422198525494055205080438383991029939544229173673133991109703578363559046816897460546040959622726923849 : Int) * 3549258561561583932286225 * 5236781989746546366392166342869890227886481735465656868499374588175817378238681865493421708450390625 := rfl
  have hBridge23 : ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH1) = N3.frac (58752437874364968855422198525494055205080438383991029939544229173673133991109703578363559046816897460546040959622726923849) (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 + (58752437874364968855422198525494055205080438383991029939544229173673133991109703578363559046816897460546040959622726923849 : Int) * 1) * (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) = (6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724 : Int) * 1 * 6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH1)) = N3.frac (6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724) (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724 : Int) * 6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 = (6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724 : Int) * 6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082E0LogY ^ 2) * q11EdgeS003G011082E0LogH1)) = q11EdgeS003G011082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 0 5 q11EdgeS003G011082E0LogH1 q11EdgeS003G011082E0LogH0 q11EdgeS003G011082E0LogH1_exact hBridge32
theorem q11EdgeS003G011082E0LogP0_exact : (q11EdgeS003G011082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082E0LogP0 := by
  have hBridge1 : q11EdgeS003G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082E0LogP1_exact : (q11EdgeS003G011082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082E0LogP1 := by
  have hBridge1 : q11EdgeS003G011082E0LogP1 = N3.frac (99272668384391597270289) (3549258561561583932286225) := rfl
  have hBridge2 : q11EdgeS003G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt4 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge8 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge10 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (99272668384391597270289 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1 * 3549258561561583932286225 := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogP0 * (q11EdgeS003G011082E0LogY ^ 2)) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99272668384391597270289 : Int) * 3549258561561583932286225 = (99272668384391597270289 : Int) * 3549258561561583932286225 := rfl
  have hBridge19 : (q11EdgeS003G011082E0LogP0 * (q11EdgeS003G011082E0LogY ^ 2)) = q11EdgeS003G011082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 0 q11EdgeS003G011082E0LogP0 q11EdgeS003G011082E0LogP1 q11EdgeS003G011082E0LogP0_exact hBridge19
theorem q11EdgeS003G011082E0LogP2_exact : (q11EdgeS003G011082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082E0LogP2 := by
  have hBridge1 : q11EdgeS003G011082E0LogP2 = N3.frac (9855062688157382983363112374108049796122143521) (12597236336818203880089233280246509345955324750625) := rfl
  have hBridge2 : q11EdgeS003G011082E0LogP1 = N3.frac (99272668384391597270289) (3549258561561583932286225) := rfl
  have hBridge3 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt4 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge8 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge10 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge9.trans hBridge8
  have hInt11 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12597236336818203880089233280246509345955324750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99272668384391597270289 : Int) * (99272668384391597270289 : Int) * (12597236336818203880089233280246509345955324750625 : Int) = (9855062688157382983363112374108049796122143521 : Int) * 3549258561561583932286225 * 3549258561561583932286225 := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogP1 * (q11EdgeS003G011082E0LogY ^ 2)) = N3.frac (9855062688157382983363112374108049796122143521) (12597236336818203880089233280246509345955324750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12597236336818203880089233280246509345955324750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12597236336818203880089233280246509345955324750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9855062688157382983363112374108049796122143521 : Int) * 12597236336818203880089233280246509345955324750625 = (9855062688157382983363112374108049796122143521 : Int) * 12597236336818203880089233280246509345955324750625 := rfl
  have hBridge19 : (q11EdgeS003G011082E0LogP1 * (q11EdgeS003G011082E0LogY ^ 2)) = q11EdgeS003G011082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 1 q11EdgeS003G011082E0LogP1 q11EdgeS003G011082E0LogP2 q11EdgeS003G011082E0LogP1_exact hBridge19
theorem q11EdgeS003G011082E0LogP3_exact : (q11EdgeS003G011082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082E0LogP3 := by
  have hBridge1 : q11EdgeS003G011082E0LogP3 = N3.frac (978338370148838700555900249396462309101988233380789854444451087147569) (44710848920466695140019415938504994028463080538105868057963969784247640625) := rfl
  have hBridge2 : q11EdgeS003G011082E0LogP2 = N3.frac (9855062688157382983363112374108049796122143521) (12597236336818203880089233280246509345955324750625) := rfl
  have hBridge3 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt4 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge8 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge10 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge9.trans hBridge8
  have hInt11 : (12597236336818203880089233280246509345955324750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44710848920466695140019415938504994028463080538105868057963969784247640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9855062688157382983363112374108049796122143521 : Int) * (99272668384391597270289 : Int) * (44710848920466695140019415938504994028463080538105868057963969784247640625 : Int) = (978338370148838700555900249396462309101988233380789854444451087147569 : Int) * 12597236336818203880089233280246509345955324750625 * 3549258561561583932286225 := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogP2 * (q11EdgeS003G011082E0LogY ^ 2)) = N3.frac (978338370148838700555900249396462309101988233380789854444451087147569) (44710848920466695140019415938504994028463080538105868057963969784247640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44710848920466695140019415938504994028463080538105868057963969784247640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44710848920466695140019415938504994028463080538105868057963969784247640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (978338370148838700555900249396462309101988233380789854444451087147569 : Int) * 44710848920466695140019415938504994028463080538105868057963969784247640625 = (978338370148838700555900249396462309101988233380789854444451087147569 : Int) * 44710848920466695140019415938504994028463080538105868057963969784247640625 := rfl
  have hBridge19 : (q11EdgeS003G011082E0LogP2 * (q11EdgeS003G011082E0LogY ^ 2)) = q11EdgeS003G011082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 2 q11EdgeS003G011082E0LogP2 q11EdgeS003G011082E0LogP3 q11EdgeS003G011082E0LogP2_exact hBridge19
theorem q11EdgeS003G011082E0LogP4_exact : (q11EdgeS003G011082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082E0LogP4 := by
  have hBridge1 : q11EdgeS003G011082E0LogP4 = N3.frac (97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441) (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625) := rfl
  have hBridge2 : q11EdgeS003G011082E0LogP3 = N3.frac (978338370148838700555900249396462309101988233380789854444451087147569) (44710848920466695140019415938504994028463080538105868057963969784247640625) := rfl
  have hBridge3 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt4 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge8 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge10 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge9.trans hBridge8
  have hInt11 : (44710848920466695140019415938504994028463080538105868057963969784247640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (978338370148838700555900249396462309101988233380789854444451087147569 : Int) * (99272668384391597270289 : Int) * (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 : Int) = (97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441 : Int) * 44710848920466695140019415938504994028463080538105868057963969784247640625 * 3549258561561583932286225 := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogP3 * (q11EdgeS003G011082E0LogY ^ 2)) = N3.frac (97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441) (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441 : Int) * 158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 = (97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441 : Int) * 158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 := rfl
  have hBridge19 : (q11EdgeS003G011082E0LogP3 * (q11EdgeS003G011082E0LogY ^ 2)) = q11EdgeS003G011082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 3 q11EdgeS003G011082E0LogP3 q11EdgeS003G011082E0LogP4 q11EdgeS003G011082E0LogP3_exact hBridge19
theorem q11EdgeS003G011082E0LogP5_exact : (q11EdgeS003G011082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082E0LogP5 := by
  have hBridge1 : q11EdgeS003G011082E0LogP5 = N3.frac (9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449) (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625) := rfl
  have hBridge2 : q11EdgeS003G011082E0LogP4 = N3.frac (97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441) (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625) := rfl
  have hBridge3 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt4 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge8 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge10 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge9.trans hBridge8
  have hInt11 : (158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97122260587511823678160636430698951358753211687458962767350136100200094489068462471722277441 : Int) * (99272668384391597270289 : Int) * (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 : Int) = (9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449 : Int) * 158690363325652920193702010389996673572317628347444147530284078429570223582990359560406718437890625 * 3549258561561583932286225 := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogP4 * (q11EdgeS003G011082E0LogY ^ 2)) = N3.frac (9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449) (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449 : Int) * 563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 = (9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449 : Int) * 563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 := rfl
  have hBridge19 : (q11EdgeS003G011082E0LogP4 * (q11EdgeS003G011082E0LogY ^ 2)) = q11EdgeS003G011082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 4 q11EdgeS003G011082E0LogP4 q11EdgeS003G011082E0LogP5 q11EdgeS003G011082E0LogP4_exact hBridge19
theorem q11EdgeS003G011082E0LogP6_exact : (q11EdgeS003G011082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082E0LogP6 := by
  have hBridge1 : q11EdgeS003G011082E0LogP6 = N3.frac (957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761) (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625) := rfl
  have hBridge2 : q11EdgeS003G011082E0LogP5 = N3.frac (9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449) (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625) := rfl
  have hBridge3 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hInt4 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge8 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge10 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge9.trans hBridge8
  have hInt11 : (563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9641585968046527095811486563022046376464766477016489207654973704726832574929490380816653707800001807042405924250449 : Int) * (99272668384391597270289 : Int) * (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 : Int) = (957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761 : Int) * 563233130670892016164496551292153026151632338358921841064716731822339774570942619228600333742668259687635552958322744140625 * 3549258561561583932286225 := rfl
  have hBridge15 : (q11EdgeS003G011082E0LogP5 * (q11EdgeS003G011082E0LogY ^ 2)) = N3.frac (957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761) (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761 : Int) * 1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 = (957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761 : Int) * 1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 := rfl
  have hBridge19 : (q11EdgeS003G011082E0LogP5 * (q11EdgeS003G011082E0LogY ^ 2)) = q11EdgeS003G011082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0LogY ^ 2) 5 q11EdgeS003G011082E0LogP5 q11EdgeS003G011082E0LogP6 q11EdgeS003G011082E0LogP5_exact hBridge19
def q11EdgeS003G011082E0LogPositive : QI := ⟨((1915112981059 : Rat) / 1099511627776), ((119694561339 : Rat) / 68719476736)⟩
theorem q11EdgeS003G011082E0LogPositive_exact : logPos q11EdgeS003G011082E0LogArgument q11EdgeS003G011082E0LogK = q11EdgeS003G011082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082E0LogArgument q11EdgeS003G011082E0LogK q11EdgeS003G011082E0LogDown q11EdgeS003G011082E0LogUp q11EdgeS003G011082E0LogY q11EdgeS003G011082E0LogH0 q11EdgeS003G011082E0LogP6 q11EdgeS003G011082E0LogPositive
    q11EdgeS003G011082E0LogDown_exact q11EdgeS003G011082E0LogUp_exact q11EdgeS003G011082E0LogY_exact q11EdgeS003G011082E0LogH0_exact q11EdgeS003G011082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E0LogDown = N3.frac (784435972759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082E0LogUp = N3.frac (98054496595) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G011082E0LogY = N3.frac (-315075655017) (1883947600535) := rfl
  have hBridge7 : q11EdgeS003G011082E0LogH0 = N3.frac (6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724) (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875) := rfl
  have hBridge8 : q11EdgeS003G011082E0LogP6 = N3.frac (957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761) (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (784435972759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784435972758 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1883947600535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1883947600534 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-315075655017 : Int) * 1 < (0 : Int) * 1883947600535 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315075655016 rfl
  have hBridge16 : q11EdgeS003G011082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082E0LogY) = N3.frac (315075655017) (1883947600535) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-315075655017) (1883947600535))
  have hInt18 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-315075655017 : Int) * (6254316875254177146664884262739177342873036160332131281651428279219410654271478515092967230216167754024537123501172912470724 : Int) * (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 : Int) = (-1970582986154586542850790486075041427933447464884172895837959478548652981355294622083959170710475289602834772077365079764490972136222308 : Int) * 1883947600535 * 6195564437379812177809462064213683287667955721948140251711884050045737520280368811514603671169350856563991082541550185546875 := rfl
  have hBridge22 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0) = N3.frac (-1970582986154586542850790486075041427933447464884172895837959478548652981355294622083959170710475289602834772077365079764490972136222308) (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1970582986154586542850790486075041427933447464884172895837959478548652981355294622083959170710475289602834772077365079764490972136222308 : Int) * (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 : Int) = (-3941165972309173085701580972150082855866894929768345791675918957097305962710589244167918341420950579205669544154730159528981944272444616 : Int) * 1 * 11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) = N3.frac (-3941165972309173085701580972150082855866894929768345791675918957097305962710589244167918341420950579205669544154730159528981944272444616) (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3766124311404605940137592532611137470100985722706656478217877515623559794211711296176395387319268951784877321274743155842138546584863948884262314052376708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315075655017 : Int) * (957145966505486123411708046537425779715266220660408257017832611308146699703369231889685052128767298267687390478818920796507973936782609761 : Int) * (3766124311404605940137592532611137470100985722706656478217877515623559794211711296176395387319268951784877321274743155842138546584863948884262314052376708984375 : Int) = (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937 : Int) * 1883947600535 * 1999060011188797838194430508139991339592507963610381051833035936292965668628455835746265721612966725147737720157770564084548474065643075879150390625 := rfl
  have hBridge32 : ((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) = N3.frac (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937) (3766124311404605940137592532611137470100985722706656478217877515623559794211711296176395387319268951784877321274743155842138546584863948884262314052376708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1883947600535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-315075655017 : Int) * (-315075655017 : Int) * (3549258561561583932286225 : Int) = (99272668384391597270289 : Int) * 1883947600535 * 1883947600535 := rfl
  have hBridge37 : (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) = N3.frac (99272668384391597270289) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082E0LogY ^ 2) = (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogY) := pow_two q11EdgeS003G011082E0LogY
  have hBridge39 : (q11EdgeS003G011082E0LogY ^ 2) = N3.frac (99272668384391597270289) (3549258561561583932286225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3549258561561583932286225 - (99272668384391597270289 : Int) * 1) * (3549258561561583932286225 : Int) = (3449985893177192335015936 : Int) * 1 * 3549258561561583932286225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2)) = N3.frac (3449985893177192335015936) (3549258561561583932286225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3766124311404605940137592532611137470100985722706656478217877515623559794211711296176395387319268951784877321274743155842138546584863948884262314052376708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3549258561561583932286225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3660785913715154470740906189501414470038920465938141201203013759327123859917413370850761853177107037971685221467568254696405548376934959668818188697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3449985893177192335015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937 : Int) * 3549258561561583932286225 * (3660785913715154470740906189501414470038920465938141201203013759327123859917413370850761853177107037971685221467568254696405548376934959668818188697600000000000 : Int) = (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937 : Int) * 3766124311404605940137592532611137470100985722706656478217877515623559794211711296176395387319268951784877321274743155842138546584863948884262314052376708984375 * (3449985893177192335015936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))) = N3.frac (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937) (3660785913715154470740906189501414470038920465938141201203013759327123859917413370850761853177107037971685221467568254696405548376934959668818188697600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3660785913715154470740906189501414470038920465938141201203013759327123859917413370850761853177107037971685221467568254696405548376934959668818188697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937 : Int) * (1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 : Int) = (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937 : Int) * 1 * 3660785913715154470740906189501414470038920465938141201203013759327123859917413370850761853177107037971685221467568254696405548376934959668818188697600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2)))) = N3.frac (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937) (1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G011082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G011082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G011082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((98054496595 : Int) * 1099511627776 - (784435972759 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G011082E0LogUp - q11EdgeS003G011082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (784435972759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (784435972759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (784435972759 : Int) = (1 : Int) * 1099511627776 * (784435972759 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082E0LogUp - q11EdgeS003G011082E0LogDown) / q11EdgeS003G011082E0LogDown) = N3.frac (1) (784435972759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4026864505086669917814996808451555917042812512531955321323315135259836245909154707935838038494817741768853743614325080166046103214628455635700007567360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3941165972309173085701580972150082855866894929768345791675918957097305962710589244167918341420950579205669544154730159528981944272444616 : Int) * 1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 - (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937 : Int) * 11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125) * (4026864505086669917814996808451555917042812512531955321323315135259836245909154707935838038494817741768853743614325080166046103214628455635700007567360000000000 : Int) = (-1359696701377123481304365132649920521311260015913453405846471444507988153673801426236131463376781862078721769876164126693392807666800011612122787017074303946119 : Int) * 11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 * 1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) = N3.frac (-1359696701377123481304365132649920521311260015913453405846471444507988153673801426236131463376781862078721769876164126693392807666800011612122787017074303946119) (4026864505086669917814996808451555917042812512531955321323315135259836245909154707935838038494817741768853743614325080166046103214628455635700007567360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4026864505086669917814996808451555917042812512531955321323315135259836245909154707935838038494817741768853743614325080166046103214628455635700007567360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1359696701377123481304365132649920521311260015913453405846471444507988153673801426236131463376781862078721769876164126693392807666800011612122787017074303946119 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4026864505086669917814996808451555917042812512531955321323315135259836245909154707935838038494817741768853743614325080166046103214628455635700007567360000000000) * (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 : Int) = (342477179356255416011318121992717821075887702975981912823933230261584183769294657224476455508087232052195459710806602888297836508516893540469026491781402475310786621557 : Int) * 4026864505086669917814996808451555917042812512531955321323315135259836245909154707935838038494817741768853743614325080166046103214628455635700007567360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) + ((q11EdgeS003G011082E0LogK : Rat) * L2.lo)) = N3.frac (342477179356255416011318121992717821075887702975981912823933230261584183769294657224476455508087232052195459710806602888297836508516893540469026491781402475310786621557) (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3941165972309173085701580972150082855866894929768345791675918957097305962710589244167918341420950579205669544154730159528981944272444616 : Int) * 1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 + (301573392343595582857948011529548946348809456229112189898528897057577882637365860339446682485305146730461013960905320734492793254395344919981772820937 : Int) * 11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125) * (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 : Int) = (-6798483500251002774962722840374746352906223259893458992191889044772305033102293713158608389416082295716895621310678326327046982175158606463916346845772517669981 : Int) * 11672118755761674414833108828294476721316475338172822462918254882227805058336621722917787265411000703857277954637290601500319193017578125 * 1830392956857577235370453094750707235019460232969070600601506879663561929958706685425380926588553518985842610733784127348202774188467479834409094348800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) = N3.frac (-6798483500251002774962722840374746352906223259893458992191889044772305033102293713158608389416082295716895621310678326327046982175158606463916346845772517669981) (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (784435972759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6798483500251002774962722840374746352906223259893458992191889044772305033102293713158608389416082295716895621310678326327046982175158606463916346845772517669981 : Int) * 784435972759 + (1 : Int) * 20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000) * (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 : Int) = (-6798483500225335514377238243545609385371870027522009357558446324580690017452726606932729778237046099876063355059567931515271527621306682256519682730572517669981 : Int) * 20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 * 784435972759 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) + ((q11EdgeS003G011082E0LogUp - q11EdgeS003G011082E0LogDown) / q11EdgeS003G011082E0LogDown)) = N3.frac (-6798483500225335514377238243545609385371870027522009357558446324580690017452726606932729778237046099876063355059567931515271527621306682256519682730572517669981) (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6798483500225335514377238243545609385371870027522009357558446324580690017452726606932729778237046099876063355059567931515271527621306682256519682730572517669981 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000) * (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 : Int) = (342477179421297231364882481243501935040259333876099403160159334613607915026483429209601700452769854426576153703957725623436755618545294438970832584584316819989980958603 : Int) * 20134322525433349589074984042257779585214062562659776606616575676299181229545773539679190192474088708844268718071625400830230516073142278178500037836800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) + ((q11EdgeS003G011082E0LogUp - q11EdgeS003G011082E0LogDown) / q11EdgeS003G011082E0LogDown)) + ((q11EdgeS003G011082E0LogK : Rat) * L2.hi)) = N3.frac (342477179421297231364882481243501935040259333876099403160159334613607915026483429209601700452769854426576153703957725623436755618545294438970832584584316819989980958603) (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1915112981059 : Int) * 196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 ≤ (342477179356255416011318121992717821075887702975981912823933230261584183769294657224476455508087232052195459710806602888297836508516893540469026491781402475310786621557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70556058133279955377876714964927913308416179409949160888635117294588085026406137426724136056595088127909127751250200255605076464730962719316778105158649759140761567232 rfl
  have hInt115 : (342477179356255416011318121992717821075887702975981912823933230261584183769294657224476455508087232052195459710806602888297836508516893540469026491781402475310786621557 : Int) * 1099511627776 < ((1915112981059 : Int)+1) * 196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126068185279155099202933676072745715453439900303525220035354879544271106668376807296705455666784684419398183948668016549377643418795817341020136326841350240859238432767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) + ((q11EdgeS003G011082E0LogK : Rat) * L2.lo))) = N3.frac (1915112981059) 1099511627776 := root129_rdn_cert (1915112981059 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1915112981424 : Int)-1) * 196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 < (342477179421297231364882481243501935040259333876099403160159334613607915026483429209601700452769854426576153703957725623436755618545294438970832584584316819989980958603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13563728910497691370979326579871403976845032937188041433126742322639895200979186457057951301992813226184023055573547398415356363004797530326794332079939804829400956927 rfl
  have hInt119 : (342477179421297231364882481243501935040259333876099403160159334613607915026483429209601700452769854426576153703957725623436755618545294438970832584584316819989980958603 : Int) * 1099511627776 ≤ (1915112981424 : Int) * 196624243412435054580810391037673628761856079713474380923989996838859191694782944723429591723379772547307311699918216804982719883526780060336914432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183060514501937363209831064457802224785011046776286339490863254516219296493803758266371640421386959321123288644344669406567363520521982530010120099920060195170599043072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) + ((q11EdgeS003G011082E0LogUp - q11EdgeS003G011082E0LogDown) / q11EdgeS003G011082E0LogDown)) + ((q11EdgeS003G011082E0LogK : Rat) * L2.hi))) = N3.frac (1915112981424) 1099511627776 := root129_rup_cert (1915112981424 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082E0LogPositive.lo = N3.frac (1915112981059) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G011082E0LogPositive.hi = N3.frac (119694561339) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1915112981059 : Int) * 1099511627776 = (1915112981059 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) + ((q11EdgeS003G011082E0LogK : Rat) * L2.lo))) = q11EdgeS003G011082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1915112981424 : Int) * 68719476736 = (119694561339 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082E0LogY * q11EdgeS003G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082E0LogY) * q11EdgeS003G011082E0LogP6) / ((1 : Rat) - (q11EdgeS003G011082E0LogY ^ 2))))) + ((q11EdgeS003G011082E0LogUp - q11EdgeS003G011082E0LogDown) / q11EdgeS003G011082E0LogDown)) + ((q11EdgeS003G011082E0LogK : Rat) * L2.hi))) = q11EdgeS003G011082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082E0LogValue : QI := ⟨((1915112981059 : Rat) / 1099511627776), ((119694561339 : Rat) / 68719476736)⟩
theorem q11EdgeS003G011082E0LogValue_exact : logI q11EdgeS003G011082E0LogArgument = q11EdgeS003G011082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082E0LogArgument q11EdgeS003G011082E0LogK q11EdgeS003G011082E0LogPositive q11EdgeS003G011082E0LogValue q11EdgeS003G011082E0LogK_exact q11EdgeS003G011082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E0LogArgument = N3.frac (2229622525290411292427627143324261934321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (2229622525290411292427627143324261934321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2229622525290411292427627143324261934320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082E0LogPositive.lo = N3.frac (1915112981059) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G011082E0LogPositive.hi = N3.frac (119694561339) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G011082E0LogValue.lo = N3.frac (1915112981059) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G011082E0LogValue.hi = N3.frac (119694561339) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1915112981059 : Int) * 1099511627776 = (1915112981059 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G011082E0LogPositive.lo = q11EdgeS003G011082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (119694561339 : Int) * 68719476736 = (119694561339 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G011082E0LogPositive.hi = q11EdgeS003G011082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082E0AtanMagnitude : Rat := ((46964924777471382361 : Rat) / 4890640646875000000)
def q11EdgeS003G011082E0AtanReduced : Rat := ((4890640646875000000 : Rat) / 46964924777471382361)
def q11EdgeS003G011082E0AtanRatio : Rat := ((4890640646875000000 : Rat) / 46964924777471382361)
def q11EdgeS003G011082E0AtanDown : Rat := ((28624107693 : Rat) / 274877906944)
def q11EdgeS003G011082E0AtanUp : Rat := ((114496430773 : Rat) / 1099511627776)
def q11EdgeS003G011082E0AtanIndex : Nat := 0
theorem q11EdgeS003G011082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082E0AtanArgument = q11EdgeS003G011082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082E0AtanArgument = N3.frac (46964924777471382361) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (46964924777471382361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46964924777471382361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082E0AtanMagnitude = N3.frac (46964924777471382361) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46964924777471382361 : Int) * 4890640646875000000 = (46964924777471382361 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082E0AtanArgument = q11EdgeS003G011082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082E0AtanMagnitude = q11EdgeS003G011082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G011082E0AtanMagnitude = N3.frac (46964924777471382361) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (46964924777471382361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42074284130596382360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (46964924777471382361 : Int) = (4890640646875000000 : Int) * 1 * (46964924777471382361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082E0AtanMagnitude) = N3.frac (4890640646875000000) (46964924777471382361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082E0AtanReduced = N3.frac (4890640646875000000) (46964924777471382361) := rfl
  have hInt14 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 46964924777471382361 = (4890640646875000000 : Int) * 46964924777471382361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082E0AtanMagnitude) = q11EdgeS003G011082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082E0AtanIndex_exact : atIdx q11EdgeS003G011082E0AtanReduced = q11EdgeS003G011082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G011082E0AtanReduced = N3.frac (4890640646875000000) (46964924777471382361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46964924777471382361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46964924777471382360 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4890640646875000000 : Int) * 8 < (1 : Int) * 46964924777471382361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7839799602471382360 rfl
  have hBridge13 : q11EdgeS003G011082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G011082E0AtanIndex]
theorem q11EdgeS003G011082E0AtanRatio_exact : (q11EdgeS003G011082E0AtanReduced - (q11EdgeS003G011082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082E0AtanReduced * ((q11EdgeS003G011082E0AtanIndex : Rat) / 4)) = q11EdgeS003G011082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G011082E0AtanReduced = N3.frac (4890640646875000000) (46964924777471382361) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G011082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G011082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 1 - (0 : Int) * 46964924777471382361) * (46964924777471382361 : Int) = (4890640646875000000 : Int) * 46964924777471382361 * 1 := rfl
  have hBridge16 : (q11EdgeS003G011082E0AtanReduced - ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (4890640646875000000) (46964924777471382361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46964924777471382361 * 1 := rfl
  have hBridge22 : (q11EdgeS003G011082E0AtanReduced * ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082E0AtanReduced * ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4890640646875000000 : Int) * 1 * (46964924777471382361 : Int) = (4890640646875000000 : Int) * 46964924777471382361 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082E0AtanReduced - ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082E0AtanReduced * ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4890640646875000000) (46964924777471382361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082E0AtanRatio = N3.frac (4890640646875000000) (46964924777471382361) := rfl
  have hInt35 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46964924777471382361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4890640646875000000 : Int) * 46964924777471382361 = (4890640646875000000 : Int) * 46964924777471382361 := rfl
  have hBridge38 : ((q11EdgeS003G011082E0AtanReduced - ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082E0AtanReduced * ((q11EdgeS003G011082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082E0AtanDown_exact : rdn q11EdgeS003G011082E0AtanRatio = q11EdgeS003G011082E0AtanDown := by
  have hBridge1 : q11EdgeS003G011082E0AtanRatio = N3.frac (4890640646875000000) (46964924777471382361) := rfl
  have hInt2 : 0 < (46964924777471382361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114496430772 : Int) * 46964924777471382361 ≤ (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17061221892621587308 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 < ((114496430772 : Int)+1) * 46964924777471382361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29903702884849795052 rfl
  have hBridge5 : (rdn q11EdgeS003G011082E0AtanRatio) = N3.frac (114496430772) 1099511627776 := root129_rdn_cert (114496430772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114496430772 : Int) * 274877906944 = (28624107693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082E0AtanRatio) = q11EdgeS003G011082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082E0AtanUp_exact : rup q11EdgeS003G011082E0AtanRatio = q11EdgeS003G011082E0AtanUp := by
  have hBridge1 : q11EdgeS003G011082E0AtanRatio = N3.frac (4890640646875000000) (46964924777471382361) := rfl
  have hInt2 : 0 < (46964924777471382361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114496430773 : Int)-1) * 46964924777471382361 < (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17061221892621587307 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 ≤ (114496430773 : Int) * 46964924777471382361 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29903702884849795053 rfl
  have hBridge5 : (rup q11EdgeS003G011082E0AtanRatio) = N3.frac (114496430773) 1099511627776 := root129_rup_cert (114496430773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082E0AtanUp = N3.frac (114496430773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114496430773 : Int) * 1099511627776 = (114496430773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082E0AtanRatio) = q11EdgeS003G011082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082E0AtanH0 : Rat := ((944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G011082E0AtanH1 : Rat := ((12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G011082E0AtanH2 : Rat := ((32959536769345826308400919961781278697286928766358430676503487446745717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G011082E0AtanH3 : Rat := ((62273944256064359754122619486196966551129982071 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G011082E0AtanH4 : Rat := ((823762445114073401570255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G011082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082E0AtanP1 : Rat := ((819339541220461782249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G011082E0AtanP2 : Rat := ((671317283807356792000478612850405491498001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G011082E0AtanP3 : Rat := ((550036795328086251223632245175428638117859210435527117280784249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G011082E0AtanP4 : Rat := ((450666895538487225686539863745990286672462198602845296814967182479180651094986996001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G011082E0AtanP5 : Rat := ((369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G011082E0AtanP6 : Rat := ((302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G011082E0AtanH6_exact : hsum (-q11EdgeS003G011082E0AtanDown ^ 2) 6 0 = q11EdgeS003G011082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge8 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (-819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082E0AtanH5_exact : hsum (-q11EdgeS003G011082E0AtanDown ^ 2) 5 1 = q11EdgeS003G011082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge8 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (-819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-819339541220461782249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH6)) = q11EdgeS003G011082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E0AtanDown ^ 2) 5 0 q11EdgeS003G011082E0AtanH6 q11EdgeS003G011082E0AtanH5 q11EdgeS003G011082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b29cab11fdb978e : q11EdgeS003G011082E0AtanH4 = N3.frac (823762445114073401570255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanH4_exact : hsum (-q11EdgeS003G011082E0AtanDown ^ 2) 4 2 = q11EdgeS003G011082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge8 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (-819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E0AtanH4 = N3.frac (823762445114073401570255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b29cab11fdb978e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-819339541220461782249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-819339541220461782249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH5) = N3.frac (-819339541220461782249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-819339541220461782249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823762445114073401570255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH5)) = N3.frac (823762445114073401570255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823762445114073401570255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823762445114073401570255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH5)) = q11EdgeS003G011082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E0AtanDown ^ 2) 4 1 q11EdgeS003G011082E0AtanH5 q11EdgeS003G011082E0AtanH4 q11EdgeS003G011082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0c094adf81d83ef : q11EdgeS003G011082E0AtanH3 = N3.frac (62273944256064359754122619486196966551129982071) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanH3_exact : hsum (-q11EdgeS003G011082E0AtanDown ^ 2) 3 3 = q11EdgeS003G011082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge8 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (-819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E0AtanH3 = N3.frac (62273944256064359754122619486196966551129982071) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0c094adf81d83ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E0AtanH4 = N3.frac (823762445114073401570255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b29cab11fdb978e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-819339541220461782249 : Int) * (823762445114073401570255 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-74993460428267858920280452797259921387267055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH4) = N3.frac (-74993460428267858920280452797259921387267055) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-74993460428267858920280452797259921387267055 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62273944256064359754122619486196966551129982071 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH4)) = N3.frac (62273944256064359754122619486196966551129982071) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62273944256064359754122619486196966551129982071 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62273944256064359754122619486196966551129982071 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH4)) = q11EdgeS003G011082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E0AtanDown ^ 2) 3 2 q11EdgeS003G011082E0AtanH4 q11EdgeS003G011082E0AtanH3 q11EdgeS003G011082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78f913ac52611ad2 : q11EdgeS003G011082E0AtanH2 = N3.frac (32959536769345826308400919961781278697286928766358430676503487446745717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanH2_exact : hsum (-q11EdgeS003G011082E0AtanDown ^ 2) 2 4 = q11EdgeS003G011082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge8 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (-819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E0AtanH2 = N3.frac (32959536769345826308400919961781278697286928766358430676503487446745717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78f913ac52611ad2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E0AtanH3 = N3.frac (62273944256064359754122619486196966551129982071) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0c094adf81d83ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-819339541220461782249 : Int) * (62273944256064359754122619486196966551129982071 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-51023504916752383725768525085381258526806632442310924043232076057679 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH3) = N3.frac (-51023504916752383725768525085381258526806632442310924043232076057679) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-51023504916752383725768525085381258526806632442310924043232076057679 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32959536769345826308400919961781278697286928766358430676503487446745717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH3)) = N3.frac (32959536769345826308400919961781278697286928766358430676503487446745717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32959536769345826308400919961781278697286928766358430676503487446745717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32959536769345826308400919961781278697286928766358430676503487446745717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH3)) = q11EdgeS003G011082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E0AtanDown ^ 2) 2 3 q11EdgeS003G011082E0AtanH3 q11EdgeS003G011082E0AtanH2 q11EdgeS003G011082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9cdf5a9a0d22aa31 : q11EdgeS003G011082E0AtanH1 = N3.frac (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanH1_exact : hsum (-q11EdgeS003G011082E0AtanDown ^ 2) 1 5 = q11EdgeS003G011082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge8 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (-819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E0AtanH1 = N3.frac (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cdf5a9a0d22aa31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E0AtanH2 = N3.frac (32959536769345826308400919961781278697286928766358430676503487446745717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_78f913ac52611ad2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-819339541220461782249 : Int) * (32959536769345826308400919961781278697286928766358430676503487446745717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-27005051735434750416062362703243269566233651827053866108729573430004571320669456244927377533 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH2) = N3.frac (-27005051735434750416062362703243269566233651827053866108729573430004571320669456244927377533) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-27005051735434750416062362703243269566233651827053866108729573430004571320669456244927377533 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH2)) = N3.frac (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH2)) = q11EdgeS003G011082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E0AtanDown ^ 2) 1 4 q11EdgeS003G011082E0AtanH2 q11EdgeS003G011082E0AtanH1 q11EdgeS003G011082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8afdbac535e2449a : q11EdgeS003G011082E0AtanH0 = N3.frac (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanH0_exact : hsum (-q11EdgeS003G011082E0AtanDown ^ 2) 0 6 = q11EdgeS003G011082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge8 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (-819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082E0AtanH0 = N3.frac (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8afdbac535e2449a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082E0AtanH1 = N3.frac (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cdf5a9a0d22aa31
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-819339541220461782249 : Int) * (12467126459014130040165438352492039663378344349501005705592436447732975092580145741354945703561 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3404936557755372512767127127974582159316313507811228468513439427943344209533509113997403545615623506472894428629563 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH1) = N3.frac (-3404936557755372512767127127974582159316313507811228468513439427943344209533509113997403545615623506472894428629563) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3404936557755372512767127127974582159316313507811228468513439427943344209533509113997403545615623506472894428629563 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH1)) = N3.frac (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082E0AtanDown ^ 2)) * q11EdgeS003G011082E0AtanH1)) = q11EdgeS003G011082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082E0AtanDown ^ 2) 0 5 q11EdgeS003G011082E0AtanH1 q11EdgeS003G011082E0AtanH0 q11EdgeS003G011082E0AtanH1_exact hBridge33
theorem q11EdgeS003G011082E0AtanP0_exact : (q11EdgeS003G011082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5440dd38b4e9a0ef : q11EdgeS003G011082E0AtanP1 = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanP1_exact : (q11EdgeS003G011082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G011082E0AtanP1 = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5440dd38b4e9a0ef
  have hBridge2 : q11EdgeS003G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge10 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (819339541220461782249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0AtanP0 * (q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (819339541220461782249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (819339541220461782249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E0AtanP0 * (q11EdgeS003G011082E0AtanDown ^ 2)) = q11EdgeS003G011082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0AtanDown ^ 2) 0 q11EdgeS003G011082E0AtanP0 q11EdgeS003G011082E0AtanP1 q11EdgeS003G011082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e80a04b60eff25bb : q11EdgeS003G011082E0AtanP2 = N3.frac (671317283807356792000478612850405491498001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanP2_exact : (q11EdgeS003G011082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G011082E0AtanP2 = N3.frac (671317283807356792000478612850405491498001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e80a04b60eff25bb
  have hBridge2 : q11EdgeS003G011082E0AtanP1 = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5440dd38b4e9a0ef
  have hBridge3 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge10 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (819339541220461782249 : Int) * (819339541220461782249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (671317283807356792000478612850405491498001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0AtanP1 * (q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (671317283807356792000478612850405491498001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (671317283807356792000478612850405491498001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (671317283807356792000478612850405491498001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E0AtanP1 * (q11EdgeS003G011082E0AtanDown ^ 2)) = q11EdgeS003G011082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0AtanDown ^ 2) 1 q11EdgeS003G011082E0AtanP1 q11EdgeS003G011082E0AtanP2 q11EdgeS003G011082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_455b74990a658511 : q11EdgeS003G011082E0AtanP3 = N3.frac (550036795328086251223632245175428638117859210435527117280784249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanP3_exact : (q11EdgeS003G011082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G011082E0AtanP3 = N3.frac (550036795328086251223632245175428638117859210435527117280784249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_455b74990a658511
  have hBridge2 : q11EdgeS003G011082E0AtanP2 = N3.frac (671317283807356792000478612850405491498001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e80a04b60eff25bb
  have hBridge3 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge10 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (671317283807356792000478612850405491498001 : Int) * (819339541220461782249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (550036795328086251223632245175428638117859210435527117280784249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0AtanP2 * (q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (550036795328086251223632245175428638117859210435527117280784249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (550036795328086251223632245175428638117859210435527117280784249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (550036795328086251223632245175428638117859210435527117280784249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E0AtanP2 * (q11EdgeS003G011082E0AtanDown ^ 2)) = q11EdgeS003G011082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0AtanDown ^ 2) 2 q11EdgeS003G011082E0AtanP2 q11EdgeS003G011082E0AtanP3 q11EdgeS003G011082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_521b146c6e6e1c4f : q11EdgeS003G011082E0AtanP4 = N3.frac (450666895538487225686539863745990286672462198602845296814967182479180651094986996001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanP4_exact : (q11EdgeS003G011082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G011082E0AtanP4 = N3.frac (450666895538487225686539863745990286672462198602845296814967182479180651094986996001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_521b146c6e6e1c4f
  have hBridge2 : q11EdgeS003G011082E0AtanP3 = N3.frac (550036795328086251223632245175428638117859210435527117280784249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_455b74990a658511
  have hBridge3 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge10 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (550036795328086251223632245175428638117859210435527117280784249 : Int) * (819339541220461782249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (450666895538487225686539863745990286672462198602845296814967182479180651094986996001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0AtanP3 * (q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (450666895538487225686539863745990286672462198602845296814967182479180651094986996001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450666895538487225686539863745990286672462198602845296814967182479180651094986996001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (450666895538487225686539863745990286672462198602845296814967182479180651094986996001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E0AtanP3 * (q11EdgeS003G011082E0AtanDown ^ 2)) = q11EdgeS003G011082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0AtanDown ^ 2) 3 q11EdgeS003G011082E0AtanP3 q11EdgeS003G011082E0AtanP4 q11EdgeS003G011082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95deed0cc130c117 : q11EdgeS003G011082E0AtanP5 = N3.frac (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanP5_exact : (q11EdgeS003G011082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G011082E0AtanP5 = N3.frac (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_95deed0cc130c117
  have hBridge2 : q11EdgeS003G011082E0AtanP4 = N3.frac (450666895538487225686539863745990286672462198602845296814967182479180651094986996001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_521b146c6e6e1c4f
  have hBridge3 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge10 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450666895538487225686539863745990286672462198602845296814967182479180651094986996001 : Int) * (819339541220461782249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0AtanP4 * (q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E0AtanP4 * (q11EdgeS003G011082E0AtanDown ^ 2)) = q11EdgeS003G011082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0AtanDown ^ 2) 4 q11EdgeS003G011082E0AtanP4 q11EdgeS003G011082E0AtanP5 q11EdgeS003G011082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f805c9c1c3dc7e96 : q11EdgeS003G011082E0AtanP6 = N3.frac (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanP6_exact : (q11EdgeS003G011082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G011082E0AtanP6 = N3.frac (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f805c9c1c3dc7e96
  have hBridge2 : q11EdgeS003G011082E0AtanP5 = N3.frac (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_95deed0cc130c117
  have hBridge3 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28624107693 : Int) * (28624107693 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (819339541220461782249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082E0AtanDown ^ 2) = (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanDown) := pow_two q11EdgeS003G011082E0AtanDown
  have hBridge10 : (q11EdgeS003G011082E0AtanDown ^ 2) = N3.frac (819339541220461782249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (369249207433753898319411782188016293044100235170359554799448245080810184952053965382065242068859095786249 : Int) * (819339541220461782249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082E0AtanP5 * (q11EdgeS003G011082E0AtanDown ^ 2)) = N3.frac (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082E0AtanP5 * (q11EdgeS003G011082E0AtanDown ^ 2)) = q11EdgeS003G011082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082E0AtanDown ^ 2) 5 q11EdgeS003G011082E0AtanP5 q11EdgeS003G011082E0AtanP6 q11EdgeS003G011082E0AtanP5_exact hBridge19
def q11EdgeS003G011082E0AtanSeries : QI := ⟨((26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Rat) / (5005 * 2 ^ 494)), ((26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G011082E0AtanShifted : QI := ⟨((26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Rat) / (5005 * 2 ^ 494)), ((26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G011082E0AtanPositive : QI := ⟨((7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS003G011082E0AtanValue : QI := ⟨((1613023584787 : Rat) / 1099511627776), ((1613023584789 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a85f5f7add4cf156 : q11EdgeS003G011082E0AtanSeries.lo = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f2196fb31efdcf2 : q11EdgeS003G011082E0AtanSeries.hi = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanSeries_exact : atser q11EdgeS003G011082E0AtanRatio = q11EdgeS003G011082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082E0AtanRatio q11EdgeS003G011082E0AtanDown q11EdgeS003G011082E0AtanUp q11EdgeS003G011082E0AtanH0 q11EdgeS003G011082E0AtanP6 q11EdgeS003G011082E0AtanSeries
    q11EdgeS003G011082E0AtanDown_exact q11EdgeS003G011082E0AtanUp_exact q11EdgeS003G011082E0AtanH0_exact q11EdgeS003G011082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E0AtanDown = N3.frac (28624107693) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G011082E0AtanUp = N3.frac (114496430773) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082E0AtanH0 = N3.frac (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8afdbac535e2449a
  have hBridge7 : q11EdgeS003G011082E0AtanP6 = N3.frac (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f805c9c1c3dc7e96
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (28624107693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28624107693 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G011082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28624107693 : Int) * (944705837542986783532697275281731125025414912687763581978992370611719335917118121223158378212552659100436591588128197 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (27041361632036216208715605794431938638197523822782736853890111680015222559182032024093514303551332158524413500936439411217919521 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanH0) = N3.frac (27041361632036216208715605794431938638197523822782736853890111680015222559182032024093514303551332158524413500936439411217919521) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28624107693 : Int) * (302540476214791045320863605031870292617774044216827053834601771766999066719091763406772362890110753422076578010800060486494001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8659951172663683880756443570196471953098587127602601431717549724827188189197774814904728680902606930650888252674056648456318256622449693 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanP6) = N3.frac (8659951172663683880756443570196471953098587127602601431717549724827188189197774814904728680902606930650888252674056648456318256622449693) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8659951172663683880756443570196471953098587127602601431717549724827188189197774814904728680902606930650888252674056648456318256622449693 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8659951172663683880756443570196471953098587127602601431717549724827188189197774814904728680902606930650888252674056648456318256622449693 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanP6) / (13 : Rat)) = N3.frac (8659951172663683880756443570196471953098587127602601431717549724827188189197774814904728680902606930650888252674056648456318256622449693) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27041361632036216208715605794431938638197523822782736853890111680015222559182032024093514303551332158524413500936439411217919521 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8659951172663683880756443570196471953098587127602601431717549724827188189197774814904728680902606930650888252674056648456318256622449693 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanH0) - ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanP6) / (13 : Rat))) = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27041361632036216208715605794431938638197523822782736853890111680015222559182032024093514303551332158524413500936439411217919521 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8659951172663683880756443570196471953098587127602601431717549724827188189197774814904728680902606930650888252674056648456318256622449693 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26561437723038621475448937395079234359145988309872041214637144658144503466780942165199319961768556798107445310213379775900244612467834388529431234731933 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanH0) + ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanP6) / (13 : Rat))) = N3.frac (26561437723038621475448937395079234359145988309872041214637144658144503466780942165199319961768556798107445310213379775900244612467834388529431234731933) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114496430773 : Int) * 274877906944 - (28624107693 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G011082E0AtanUp - q11EdgeS003G011082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((26561437723038621475448937395079234359145988309872041214637144658144503466780942165199319961768556798107445310213379775900244612467834388529431234731933 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanH0) + ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G011082E0AtanUp - q11EdgeS003G011082E0AtanDown)) = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G011082E0AtanSeries.lo = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a85f5f7add4cf156
  have hBridge52 : q11EdgeS003G011082E0AtanSeries.hi = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f2196fb31efdcf2
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanH0) - ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanP6) / (13 : Rat))) = q11EdgeS003G011082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanH0) + ((q11EdgeS003G011082E0AtanDown * q11EdgeS003G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G011082E0AtanUp - q11EdgeS003G011082E0AtanDown)) = q11EdgeS003G011082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d73cce63c4042fc : q11EdgeS003G011082E0AtanShifted.lo = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22da98d821e1a682 : q11EdgeS003G011082E0AtanShifted.hi = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanShifted_exact : atanS q11EdgeS003G011082E0AtanReduced = q11EdgeS003G011082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082E0AtanReduced q11EdgeS003G011082E0AtanRatio q11EdgeS003G011082E0AtanIndex q11EdgeS003G011082E0AtanSeries q11EdgeS003G011082E0AtanShifted
    q11EdgeS003G011082E0AtanIndex_exact q11EdgeS003G011082E0AtanRatio_exact q11EdgeS003G011082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E0AtanSeries.lo = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a85f5f7add4cf156
  have hBridge5 : q11EdgeS003G011082E0AtanSeries.hi = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3f2196fb31efdcf2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G011082E0AtanSeries.lo) = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G011082E0AtanSeries.hi) = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G011082E0AtanShifted.lo = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d73cce63c4042fc
  have hBridge17 : q11EdgeS003G011082E0AtanShifted.hi = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22da98d821e1a682
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G011082E0AtanSeries.lo) = q11EdgeS003G011082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G011082E0AtanSeries.hi) = q11EdgeS003G011082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G011082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c8ae2672b12a602b : q11EdgeS003G011082E0AtanPositive.lo = N3.frac (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f99eb6e3828d4f09 : q11EdgeS003G011082E0AtanPositive.hi = N3.frac (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082E0AtanPositive_exact : atanP q11EdgeS003G011082E0AtanMagnitude = q11EdgeS003G011082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082E0AtanMagnitude q11EdgeS003G011082E0AtanReduced q11EdgeS003G011082E0AtanShifted q11EdgeS003G011082E0AtanPositive
    q11EdgeS003G011082E0AtanReduced_exact q11EdgeS003G011082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E0AtanMagnitude = N3.frac (46964924777471382361) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (46964924777471382361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42074284130596382360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082E0AtanShifted.lo = N3.frac (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7d73cce63c4042fc
  have hBridge24 : q11EdgeS003G011082E0AtanShifted.hi = N3.frac (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22da98d821e1a682
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (26561437723271442455615306194259993761288673922316199615292506379213870407382484541967803584568402315472078055533803226821163794583504192123109081341853 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082E0AtanShifted.hi) = N3.frac (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (26561437723031953313045986358491051897596937026468155302548890655042080953492825230293637675161080157023150302876778591945685588848523023471831948468323 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082E0AtanShifted.lo) = N3.frac (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082E0AtanPositive.lo = N3.frac (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8ae2672b12a602b
  have hBridge46 : q11EdgeS003G011082E0AtanPositive.hi = N3.frac (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f99eb6e3828d4f09
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082E0AtanShifted.hi) = q11EdgeS003G011082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082E0AtanShifted.lo) = q11EdgeS003G011082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082E0AtanValue_exact : atanI q11EdgeS003G011082E0AtanArgument = q11EdgeS003G011082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082E0AtanArgument q11EdgeS003G011082E0AtanMagnitude q11EdgeS003G011082E0AtanPositive q11EdgeS003G011082E0AtanValue
    q11EdgeS003G011082E0AtanMagnitude_exact q11EdgeS003G011082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E0AtanArgument = N3.frac (46964924777471382361) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (46964924777471382361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46964924777471382361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082E0AtanPositive.lo = N3.frac (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c8ae2672b12a602b
  have hBridge10 : q11EdgeS003G011082E0AtanPositive.hi = N3.frac (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f99eb6e3828d4f09
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1613023584787 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1856236319583439620160265330432949813931128783288831914012228522006560103357928779263897693405629968270728608092937454533865264208633856287887758125709442032894738432 rfl
  have hInt13 : (7162966385682444388511951430332668230361145468555064155011353876600629163688908200459765216121656158935853219694265401543951756719656207144529517787471152459079994007 : Int) * 1099511627776 < ((1613023584787 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3026373522395166979235014086790424361153787999223099526628421660157497881889860885955518570917112942871438201364137591588546335252252977448981720274290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS003G011082E0AtanPositive.lo) = N3.frac (1613023584787) 1099511627776 := root129_rdn_cert (1613023584787 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1613023584789 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1996077847622606818735144979805307831269494213579582877980715850081140176402114554705567268995096745460547731655094889636071016550593713540427178358469607343075098623 rfl
  have hInt17 : (7162966385687012281422894780365180546341744166663673326163412976736558218129691928354116807725738623772893289462248757115201344385849151662466045024459310077471372649 : Int) * 1099511627776 ≤ (1613023584789 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2886531994355999780660134437418066343815422568932348562659934332082917808845675110513848995327646165681619077801980156486340582910293120196442300041530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS003G011082E0AtanPositive.hi) = N3.frac (1613023584789) 1099511627776 := root129_rup_cert (1613023584789 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082E0AtanValue.lo = N3.frac (1613023584787) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082E0AtanValue.hi = N3.frac (1613023584789) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613023584787 : Int) * 1099511627776 = (1613023584787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082E0AtanPositive.lo) = q11EdgeS003G011082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613023584789 : Int) * 1099511627776 = (1613023584789 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082E0AtanPositive.hi) = q11EdgeS003G011082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082E0 : EV := ⟨⟨((15454343159 : Rat) / 274877906944), ((61817373071 : Rat) / 1099511627776)⟩, ⟨((1915112981059 : Rat) / 2199023255552), ((119694561339 : Rat) / 137438953472)⟩, ⟨((1613023584787 : Rat) / 1099511627776), ((1613023584789 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082E0AtU_exact : edge q11EdgeS003G011082E0U q11EdgeS003G011082Y = q11EdgeS003G011082E0 := by
  refine q11Edge082_exact q11EdgeS003G011082E0U q11EdgeS003G011082Y q11EdgeS003G011082E0LogArgument q11EdgeS003G011082E0AtanArgument q11EdgeS003G011082E0LogValue q11EdgeS003G011082E0AtanValue q11EdgeS003G011082E0
    q11EdgeS003G011082E0LogArgument_exact q11EdgeS003G011082E0AtanArgument_exact q11EdgeS003G011082E0LogValue_exact q11EdgeS003G011082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082E0U = N3.frac (46964924777471382361) (19764773452254445000) := rfl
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
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (46964924777471382361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46964924777471382361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082E0LogValue.lo = N3.frac (1915112981059) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G011082E0LogValue.hi = N3.frac (119694561339) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1915112981059 : Int) * (2199023255552 : Int) = (1915112981059 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.lo) = N3.frac (1915112981059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (119694561339 : Int) * (137438953472 : Int) = (119694561339 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.hi) = N3.frac (119694561339) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082E0AtanValue.lo = N3.frac (1613023584787) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082E0AtanValue.hi = N3.frac (1613023584789) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1915112981059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-283910274493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.lo) - (1 : Rat)) = N3.frac (-283910274493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46964924777471382361 : Int) * (-283910274493 : Int) * (43463196462224311677762928640000 : Int) = (-13333824685114997108563668417973 : Int) * 19764773452254445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.lo) - (1 : Rat))) = N3.frac (-13333824685114997108563668417973) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1613023584787 : Int) * (543289955777803895972036608 : Int) = (197217967703183127227265625 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.lo) = N3.frac (197217967703183127227265625) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13333824685114997108563668417973 : Int) * 543289955777803895972036608 + (197217967703183127227265625 : Int) * 43463196462224311677762928640000) * (43463196462224311677762928640000 : Int) = (2443612731139653069617581582027 : Int) * 43463196462224311677762928640000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.lo)) = N3.frac (2443612731139653069617581582027) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((119694561339 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-17744392133 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.hi) - (1 : Rat)) = N3.frac (-17744392133) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (46964924777471382361 : Int) * (-17744392133 : Int) * (2716449778889019479860183040000 : Int) = (-833364041748299972799163366013 : Int) * 19764773452254445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.hi) - (1 : Rat))) = N3.frac (-833364041748299972799163366013) (2716449778889019479860183040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1613023584789 : Int) * (543289955777803895972036608 : Int) = (197217967703427659259609375 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.hi) = N3.frac (197217967703427659259609375) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2716449778889019479860183040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-833364041748299972799163366013 : Int) * 543289955777803895972036608 + (197217967703427659259609375 : Int) * 2716449778889019479860183040000) * (2716449778889019479860183040000 : Int) = (152725796768838323498883508987 : Int) * 2716449778889019479860183040000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.hi)) = N3.frac (152725796768838323498883508987) (2716449778889019479860183040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43463196462224311677762928640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (61817372636 : Int) * 43463196462224311677762928640000 ≤ (2443612731139653069617581582027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12519817752264860477427340541952 rfl
  have hInt80 : (2443612731139653069617581582027 : Int) * 1099511627776 < ((61817372636 : Int)+1) * 43463196462224311677762928640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30943378709959451200335588098047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.lo))) = N3.frac (61817372636) 1099511627776 := root129_rdn_cert (61817372636 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2716449778889019479860183040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((61817373071 : Int)-1) * 2716449778889019479860183040000 < (152725796768838323498883508987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190458949813992262732362022911 rfl
  have hInt84 : (152725796768838323498883508987 : Int) * 1099511627776 ≤ (61817373071 : Int) * 2716449778889019479860183040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1525990829075027217127821017088 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.hi))) = N3.frac (61817373071) 1099511627776 := root129_rup_cert (61817373071 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082E0.g.lo = N3.frac (15454343159) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (61817372636 : Int) * 274877906944 = (15454343159 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.lo))) = q11EdgeS003G011082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082E0.g.hi = N3.frac (61817373071) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (61817373071 : Int) * 1099511627776 = (61817373071 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082E0AtanValue.hi))) = q11EdgeS003G011082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082E0.l.lo = N3.frac (1915112981059) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1915112981059 : Int) * 2199023255552 = (1915112981059 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.lo) = q11EdgeS003G011082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082E0.l.hi = N3.frac (119694561339) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (119694561339 : Int) * 137438953472 = (119694561339 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082E0LogValue.hi) = q11EdgeS003G011082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082E0.a.lo = N3.frac (1613023584787) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1613023584787 : Int) * 1099511627776 = (1613023584787 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082E0AtanValue.lo = q11EdgeS003G011082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082E0.a.hi = N3.frac (1613023584789) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1613023584789 : Int) * 1099511627776 = (1613023584789 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082E0AtanValue.hi = q11EdgeS003G011082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082E0_exact : edge (q11EdgeS003G011082X) q11EdgeS003G011082Y = q11EdgeS003G011082E0 := by
  rw [q11EdgeS003G011082E0U_exact]
  exact q11EdgeS003G011082E0AtU_exact

end Li2Lean.P0.Q11Data
end
