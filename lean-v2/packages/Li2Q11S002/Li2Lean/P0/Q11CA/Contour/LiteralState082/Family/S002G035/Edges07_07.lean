/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P07U : Rat := ((794587493302992142147 : Rat) / 629930604373437780625)
def q11EdgeS002G035082P07LogArgument : Rat := ((647529648510248248206099535644827853769609 : Rat) / 396812566326284589550507270998125625390625)
def q11EdgeS002G035082P07AtanArgument : Rat := ((794587493302992142147 : Rat) / 127123420331250000000)
theorem q11EdgeS002G035082P07U_exact : q11EdgeS002G035082X - pinnedEdge 7 = q11EdgeS002G035082P07U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (36 : Int) * 5039444834987502245000) * (629930604373437780625 : Int) = (794587493302992142147 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 7) = N3.frac (794587493302992142147) (629930604373437780625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P07U = N3.frac (794587493302992142147) (629930604373437780625) := rfl
  have hInt9 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (794587493302992142147 : Int) * 629930604373437780625 = (794587493302992142147 : Int) * 629930604373437780625 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 7) = q11EdgeS002G035082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P07LogArgument_exact : q11EdgeS002G035082P07U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P07LogArgument := by
  have hBridge1 : q11EdgeS002G035082P07U = N3.frac (794587493302992142147) (629930604373437780625) := rfl
  have hInt2 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (794587493302992142147 : Int) * (794587493302992142147 : Int) * (396812566326284589550507270998125625390625 : Int) = (631369284513532582346372973144827853769609 : Int) * 629930604373437780625 * 629930604373437780625 := rfl
  have hBridge6 : (q11EdgeS002G035082P07U * q11EdgeS002G035082P07U) = N3.frac (631369284513532582346372973144827853769609) (396812566326284589550507270998125625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07U ^ 2) = (q11EdgeS002G035082P07U * q11EdgeS002G035082P07U) := pow_two q11EdgeS002G035082P07U
  have hBridge8 : (q11EdgeS002G035082P07U ^ 2) = N3.frac (631369284513532582346372973144827853769609) (396812566326284589550507270998125625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((631369284513532582346372973144827853769609 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 396812566326284589550507270998125625390625) * (396812566326284589550507270998125625390625 : Int) = (647529648510248248206099535644827853769609 : Int) * 396812566326284589550507270998125625390625 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P07U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (647529648510248248206099535644827853769609) (396812566326284589550507270998125625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P07LogArgument = N3.frac (647529648510248248206099535644827853769609) (396812566326284589550507270998125625390625) := rfl
  have hInt23 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647529648510248248206099535644827853769609 : Int) * 396812566326284589550507270998125625390625 = (647529648510248248206099535644827853769609 : Int) * 396812566326284589550507270998125625390625 := rfl
  have hBridge26 : ((q11EdgeS002G035082P07U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P07AtanArgument_exact : q11EdgeS002G035082P07U / q11EdgeS002G035082Y = q11EdgeS002G035082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P07U = N3.frac (794587493302992142147) (629930604373437780625) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127123420331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (794587493302992142147 : Int) * 1007888966997500449 * (127123420331250000000 : Int) = (794587493302992142147 : Int) * 629930604373437780625 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P07U / q11EdgeS002G035082Y) = N3.frac (794587493302992142147) (127123420331250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P07AtanArgument = N3.frac (794587493302992142147) (127123420331250000000) := rfl
  have hInt10 : (127123420331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127123420331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794587493302992142147 : Int) * 127123420331250000000 = (794587493302992142147 : Int) * 127123420331250000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P07U / q11EdgeS002G035082Y) = q11EdgeS002G035082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P07LogK : Int := 1
def q11EdgeS002G035082P07LogDown : Rat := ((897106642133 : Rat) / 1099511627776)
def q11EdgeS002G035082P07LogUp : Rat := ((448553321067 : Rat) / 549755813888)
def q11EdgeS002G035082P07LogY : Rat := ((-202404985643 : Rat) / 1996618269909)
theorem q11EdgeS002G035082P07LogK_exact : logRed q11EdgeS002G035082P07LogArgument = q11EdgeS002G035082P07LogK := by
  have hBridge1 : q11EdgeS002G035082P07LogArgument = N3.frac (647529648510248248206099535644827853769609) (396812566326284589550507270998125625390625) := rfl
  have hInt2 : (396812566326284589550507270998125625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-183721421533760562686837864813879409965836 : Int) * 647529648510248248206099535644827853769609 + (299801663568634235298825355386800691766733 : Int) * 396812566326284589550507270998125625390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P07LogArgument.num = (647529648510248248206099535644827853769609 : Int) ∧ q11EdgeS002G035082P07LogArgument.den = (396812566326284589550507270998125625390625 : Nat) := N3.canonical hInt2 (-183721421533760562686837864813879409965836) (299801663568634235298825355386800691766733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 647529648510248248206099535644827853769609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (647529648510248248206099535644827853769609 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 647529648510248248206099535644827853769609 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 396812566326284589550507270998125625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (396812566326284589550507270998125625390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 396812566326284589550507270998125625390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647529648510248248206099535644827853769609 : Int) * 1 * (396812566326284589550507270998125625390625 : Int) = (647529648510248248206099535644827853769609 : Int) * 396812566326284589550507270998125625390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P07LogArgument / pow2z (0 : Int)) = N3.frac (647529648510248248206099535644827853769609) (396812566326284589550507270998125625390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (396812566326284589550507270998125625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396812566326284589550507270998125625390624 rfl
  have hInt41 : (4 : Int) * 396812566326284589550507270998125625390625 < (647529648510248248206099535644827853769609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355338680225606386416269522941981059746326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G035082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 647529648510248248206099535644827853769609 : Int) - (Nat.log2 396812566326284589550507270998125625390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G035082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G035082P07LogDown_exact : rdn (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK) = q11EdgeS002G035082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogArgument = N3.frac (647529648510248248206099535644827853769609) (396812566326284589550507270998125625390625) := rfl
  have hInt10 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793625132652569179101014541996251250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647529648510248248206099535644827853769609 : Int) * 1 * (793625132652569179101014541996251250781250 : Int) = (647529648510248248206099535644827853769609 : Int) * 396812566326284589550507270998125625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK) = N3.frac (647529648510248248206099535644827853769609) (793625132652569179101014541996251250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793625132652569179101014541996251250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897106642133 : Int) * 793625132652569179101014541996251250781250 ≤ (647529648510248248206099535644827853769609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421153224141536984862537031358808852653334 rfl
  have hInt18 : (647529648510248248206099535644827853769609 : Int) * 1099511627776 < ((897106642133 : Int)+1) * 793625132652569179101014541996251250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372471908511032194238477510637442398127915 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK)) = N3.frac (897106642133) 1099511627776 := root129_rdn_cert (897106642133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P07LogDown = N3.frac (897106642133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897106642133 : Int) * 1099511627776 = (897106642133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK)) = q11EdgeS002G035082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P07LogUp_exact : rup (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK) = q11EdgeS002G035082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogArgument = N3.frac (647529648510248248206099535644827853769609) (396812566326284589550507270998125625390625) := rfl
  have hInt10 : (396812566326284589550507270998125625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793625132652569179101014541996251250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647529648510248248206099535644827853769609 : Int) * 1 * (793625132652569179101014541996251250781250 : Int) = (647529648510248248206099535644827853769609 : Int) * 396812566326284589550507270998125625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK) = N3.frac (647529648510248248206099535644827853769609) (793625132652569179101014541996251250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (793625132652569179101014541996251250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897106642134 : Int)-1) * 793625132652569179101014541996251250781250 < (647529648510248248206099535644827853769609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421153224141536984862537031358808852653333 rfl
  have hInt18 : (647529648510248248206099535644827853769609 : Int) * 1099511627776 ≤ (897106642134 : Int) * 793625132652569179101014541996251250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372471908511032194238477510637442398127916 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK)) = N3.frac (897106642134) 1099511627776 := root129_rup_cert (897106642134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P07LogUp = N3.frac (448553321067) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897106642134 : Int) * 549755813888 = (448553321067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P07LogArgument / pow2z q11EdgeS002G035082P07LogK)) = q11EdgeS002G035082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P07LogY_exact : logCoordinate q11EdgeS002G035082P07LogDown = q11EdgeS002G035082P07LogY := by
  have hBridge1 : q11EdgeS002G035082P07LogDown = N3.frac (897106642133) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((897106642133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-202404985643 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P07LogDown - (1 : Rat)) = N3.frac (-202404985643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((897106642133 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1996618269909 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P07LogDown + (1 : Rat)) = N3.frac (1996618269909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-202404985643 : Int) * 1099511627776 * (1996618269909 : Int) = (-202404985643 : Int) * 1099511627776 * (1996618269909 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P07LogDown - (1 : Rat)) / (q11EdgeS002G035082P07LogDown + (1 : Rat))) = N3.frac (-202404985643) (1996618269909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P07LogDown = ((q11EdgeS002G035082P07LogDown - (1 : Rat)) / (q11EdgeS002G035082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P07LogDown = N3.frac (-202404985643) (1996618269909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt23 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-202404985643 : Int) * 1996618269909 = (-202404985643 : Int) * 1996618269909 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P07LogDown = q11EdgeS002G035082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P07LogH0 : Rat := ((6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244 : Rat) / 6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895)
def q11EdgeS002G035082P07LogH1 : Rat := ((517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101 : Rat) / 1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295)
def q11EdgeS002G035082P07LogH2 : Rat := ((78004958989106662405056836908120254578569817053719972242834520772267490464 : Rat) / 387159949648878188113956089011873766605858341544811020277845296459676084695)
def q11EdgeS002G035082P07LogH3 : Rat := ((19580185161373765060369108969968463287073832028815 : Rat) / 135965391905849492770859206784765073940817299101333)
def q11EdgeS002G035082P07LogH4 : Rat := ((545926415765392338872372 : Rat) / 4872369963675388013727899)
def q11EdgeS002G035082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P07LogP1 : Rat := ((40967778213143036123449 : Rat) / 3986484515734408374868281)
def q11EdgeS002G035082P07LogP2 : Rat := ((1678358851721277217732832300565885317567655601 : Rat) / 15892058794190200453736790403414099551524099894961)
def q11EdgeS002G035082P07LogP3 : Rat := ((68758633199382704293074910872161328736948943928976804767954152287849 : Rat) / 63353446306180067145920087292852070899140455889150894227283775784310632041)
def q11EdgeS002G035082P07LogP4 : Rat := ((2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201 : Rat) / 252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521)
def q11EdgeS002G035082P07LogP5 : Rat := ((115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249 : Rat) / 1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401)
def q11EdgeS002G035082P07LogP6 : Rat := ((4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801 : Rat) / 4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681)
theorem q11EdgeS002G035082P07LogH6_exact : hsum (q11EdgeS002G035082P07LogY ^ 2) 6 0 = q11EdgeS002G035082P07LogH6 := by
  have hBridge1 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt2 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge6 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge8 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P07LogH5_exact : hsum (q11EdgeS002G035082P07LogY ^ 2) 5 1 = q11EdgeS002G035082P07LogH5 := by
  have hBridge1 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt2 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge6 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge8 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40967778213143036123449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3986484515734408374868281 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH6)) = q11EdgeS002G035082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 5 0 q11EdgeS002G035082P07LogH6 q11EdgeS002G035082P07LogH5 q11EdgeS002G035082P07LogH6_exact hBridge32
theorem q11EdgeS002G035082P07LogH4_exact : hsum (q11EdgeS002G035082P07LogY ^ 2) 4 2 = q11EdgeS002G035082P07LogH4 := by
  have hBridge1 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt2 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge6 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge8 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogH4 = N3.frac (545926415765392338872372) (4872369963675388013727899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43851329673078492123551091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40967778213143036123449 : Int) * (1 : Int) * (43851329673078492123551091 : Int) = (40967778213143036123449 : Int) * 3986484515734408374868281 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH5) = N3.frac (40967778213143036123449) (43851329673078492123551091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43851329673078492123551091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4872369963675388013727899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43851329673078492123551091 + (40967778213143036123449 : Int) * 9) * (4872369963675388013727899 : Int) = (545926415765392338872372 : Int) * 9 * 43851329673078492123551091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH5)) = N3.frac (545926415765392338872372) (4872369963675388013727899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4872369963675388013727899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4872369963675388013727899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (545926415765392338872372 : Int) * 4872369963675388013727899 = (545926415765392338872372 : Int) * 4872369963675388013727899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH5)) = q11EdgeS002G035082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 4 1 q11EdgeS002G035082P07LogH5 q11EdgeS002G035082P07LogH4 q11EdgeS002G035082P07LogH5_exact hBridge32
theorem q11EdgeS002G035082P07LogH3_exact : hsum (q11EdgeS002G035082P07LogY ^ 2) 3 3 = q11EdgeS002G035082P07LogH3 := by
  have hBridge1 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt2 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge6 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge8 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogH3 = N3.frac (19580185161373765060369108969968463287073832028815) (135965391905849492770859206784765073940817299101333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P07LogH4 = N3.frac (545926415765392338872372) (4872369963675388013727899) := rfl
  have hInt19 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4872369963675388013727899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19423627415121356110122743826395010562973899871619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40967778213143036123449 : Int) * (545926415765392338872372 : Int) * (19423627415121356110122743826395010562973899871619 : Int) = (22365392321772707178052163367636103442847451028 : Int) * 3986484515734408374868281 * 4872369963675388013727899 := rfl
  have hBridge23 : ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH4) = N3.frac (22365392321772707178052163367636103442847451028) (19423627415121356110122743826395010562973899871619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19423627415121356110122743826395010562973899871619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135965391905849492770859206784765073940817299101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19423627415121356110122743826395010562973899871619 + (22365392321772707178052163367636103442847451028 : Int) * 7) * (135965391905849492770859206784765073940817299101333 : Int) = (19580185161373765060369108969968463287073832028815 : Int) * 7 * 19423627415121356110122743826395010562973899871619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH4)) = N3.frac (19580185161373765060369108969968463287073832028815) (135965391905849492770859206784765073940817299101333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135965391905849492770859206784765073940817299101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135965391905849492770859206784765073940817299101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19580185161373765060369108969968463287073832028815 : Int) * 135965391905849492770859206784765073940817299101333 = (19580185161373765060369108969968463287073832028815 : Int) * 135965391905849492770859206784765073940817299101333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH4)) = q11EdgeS002G035082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 3 2 q11EdgeS002G035082P07LogH4 q11EdgeS002G035082P07LogH3 q11EdgeS002G035082P07LogH4_exact hBridge32
theorem q11EdgeS002G035082P07LogH2_exact : hsum (q11EdgeS002G035082P07LogY ^ 2) 2 4 = q11EdgeS002G035082P07LogH2 := by
  have hBridge1 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt2 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge6 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge8 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogH2 = N3.frac (78004958989106662405056836908120254578569817053719972242834520772267490464) (387159949648878188113956089011873766605858341544811020277845296459676084695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P07LogH3 = N3.frac (19580185161373765060369108969968463287073832028815) (135965391905849492770859206784765073940817299101333) := rfl
  have hInt19 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135965391905849492770859206784765073940817299101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77431989929775637622791217802374753321171668308962204055569059291935216939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40967778213143036123449 : Int) * (19580185161373765060369108969968463287073832028815 : Int) * (77431989929775637622791217802374753321171668308962204055569059291935216939 : Int) = (114593811866204956453123821149100251479629748951553637453092296066454705 : Int) * 3986484515734408374868281 * 135965391905849492770859206784765073940817299101333 := rfl
  have hBridge23 : ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH3) = N3.frac (114593811866204956453123821149100251479629748951553637453092296066454705) (77431989929775637622791217802374753321171668308962204055569059291935216939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77431989929775637622791217802374753321171668308962204055569059291935216939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387159949648878188113956089011873766605858341544811020277845296459676084695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77431989929775637622791217802374753321171668308962204055569059291935216939 + (114593811866204956453123821149100251479629748951553637453092296066454705 : Int) * 5) * (387159949648878188113956089011873766605858341544811020277845296459676084695 : Int) = (78004958989106662405056836908120254578569817053719972242834520772267490464 : Int) * 5 * 77431989929775637622791217802374753321171668308962204055569059291935216939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH3)) = N3.frac (78004958989106662405056836908120254578569817053719972242834520772267490464) (387159949648878188113956089011873766605858341544811020277845296459676084695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387159949648878188113956089011873766605858341544811020277845296459676084695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387159949648878188113956089011873766605858341544811020277845296459676084695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78004958989106662405056836908120254578569817053719972242834520772267490464 : Int) * 387159949648878188113956089011873766605858341544811020277845296459676084695 = (78004958989106662405056836908120254578569817053719972242834520772267490464 : Int) * 387159949648878188113956089011873766605858341544811020277845296459676084695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH3)) = q11EdgeS002G035082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 2 3 q11EdgeS002G035082P07LogH3 q11EdgeS002G035082P07LogH2 q11EdgeS002G035082P07LogH3_exact hBridge32
theorem q11EdgeS002G035082P07LogH1_exact : hsum (q11EdgeS002G035082P07LogY ^ 2) 1 5 = q11EdgeS002G035082P07LogH1 := by
  have hBridge1 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt2 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge6 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge8 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogH1 = N3.frac (517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101) (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P07LogH2 = N3.frac (78004958989106662405056836908120254578569817053719972242834520772267490464) (387159949648878188113956089011873766605858341544811020277845296459676084695) := rfl
  have hInt19 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387159949648878188113956089011873766605858341544811020277845296459676084695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40967778213143036123449 : Int) * (78004958989106662405056836908120254578569817053719972242834520772267490464 : Int) * (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) = (3195689859391039955354633706921181325273797395997222549274922060872798962358105268413658134290336 : Int) * 3986484515734408374868281 * 387159949648878188113956089011873766605858341544811020277845296459676084695 := rfl
  have hBridge23 : ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH2) = N3.frac (3195689859391039955354633706921181325273797395997222549274922060872798962358105268413658134290336) (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 + (3195689859391039955354633706921181325273797395997222549274922060872798962358105268413658134290336 : Int) * 3) * (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) = (517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101 : Int) * 3 * 1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH2)) = N3.frac (517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101) (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101 : Int) * 1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 = (517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101 : Int) * 1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH2)) = q11EdgeS002G035082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 1 4 q11EdgeS002G035082P07LogH2 q11EdgeS002G035082P07LogH1 q11EdgeS002G035082P07LogH2_exact hBridge32
theorem q11EdgeS002G035082P07LogH0_exact : hsum (q11EdgeS002G035082P07LogY ^ 2) 0 6 = q11EdgeS002G035082P07LogH0 := by
  have hBridge1 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt2 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge6 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge8 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P07LogH0 = N3.frac (6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244) (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P07LogH1 = N3.frac (517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101) (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295) := rfl
  have hInt19 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40967778213143036123449 : Int) * (517664737988646404446441678218158061925727721863181556005789544759701626777962258504362073609310101 : Int) * (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) = (21207574174683666366809857977347823724745524178815576094091007787002436646577821795419497258395089413374404417602358658349 : Int) * 3986484515734408374868281 * 1543407144387766093473261133533710641801361773401553000369543868096486483446812459707845246425059295 := rfl
  have hBridge23 : ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH1) = N3.frac (21207574174683666366809857977347823724745524178815576094091007787002436646577821795419497258395089413374404417602358658349) (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 + (21207574174683666366809857977347823724745524178815576094091007787002436646577821795419497258395089413374404417602358658349 : Int) * 1) * (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) = (6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244 : Int) * 1 * 6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH1)) = N3.frac (6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244) (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244 : Int) * 6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 = (6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244 : Int) * 6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P07LogY ^ 2) * q11EdgeS002G035082P07LogH1)) = q11EdgeS002G035082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 0 5 q11EdgeS002G035082P07LogH1 q11EdgeS002G035082P07LogH0 q11EdgeS002G035082P07LogH1_exact hBridge32
theorem q11EdgeS002G035082P07LogP0_exact : (q11EdgeS002G035082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P07LogP0 := by
  have hBridge1 : q11EdgeS002G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P07LogP1_exact : (q11EdgeS002G035082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P07LogP1 := by
  have hBridge1 : q11EdgeS002G035082P07LogP1 = N3.frac (40967778213143036123449) (3986484515734408374868281) := rfl
  have hBridge2 : q11EdgeS002G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt4 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge8 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge10 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40967778213143036123449 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1 * 3986484515734408374868281 := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogP0 * (q11EdgeS002G035082P07LogY ^ 2)) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40967778213143036123449 : Int) * 3986484515734408374868281 = (40967778213143036123449 : Int) * 3986484515734408374868281 := rfl
  have hBridge19 : (q11EdgeS002G035082P07LogP0 * (q11EdgeS002G035082P07LogY ^ 2)) = q11EdgeS002G035082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 0 q11EdgeS002G035082P07LogP0 q11EdgeS002G035082P07LogP1 q11EdgeS002G035082P07LogP0_exact hBridge19
theorem q11EdgeS002G035082P07LogP2_exact : (q11EdgeS002G035082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P07LogP2 := by
  have hBridge1 : q11EdgeS002G035082P07LogP2 = N3.frac (1678358851721277217732832300565885317567655601) (15892058794190200453736790403414099551524099894961) := rfl
  have hBridge2 : q11EdgeS002G035082P07LogP1 = N3.frac (40967778213143036123449) (3986484515734408374868281) := rfl
  have hBridge3 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt4 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge8 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge10 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge9.trans hBridge8
  have hInt11 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15892058794190200453736790403414099551524099894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40967778213143036123449 : Int) * (40967778213143036123449 : Int) * (15892058794190200453736790403414099551524099894961 : Int) = (1678358851721277217732832300565885317567655601 : Int) * 3986484515734408374868281 * 3986484515734408374868281 := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogP1 * (q11EdgeS002G035082P07LogY ^ 2)) = N3.frac (1678358851721277217732832300565885317567655601) (15892058794190200453736790403414099551524099894961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15892058794190200453736790403414099551524099894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15892058794190200453736790403414099551524099894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1678358851721277217732832300565885317567655601 : Int) * 15892058794190200453736790403414099551524099894961 = (1678358851721277217732832300565885317567655601 : Int) * 15892058794190200453736790403414099551524099894961 := rfl
  have hBridge19 : (q11EdgeS002G035082P07LogP1 * (q11EdgeS002G035082P07LogY ^ 2)) = q11EdgeS002G035082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 1 q11EdgeS002G035082P07LogP1 q11EdgeS002G035082P07LogP2 q11EdgeS002G035082P07LogP1_exact hBridge19
theorem q11EdgeS002G035082P07LogP3_exact : (q11EdgeS002G035082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P07LogP3 := by
  have hBridge1 : q11EdgeS002G035082P07LogP3 = N3.frac (68758633199382704293074910872161328736948943928976804767954152287849) (63353446306180067145920087292852070899140455889150894227283775784310632041) := rfl
  have hBridge2 : q11EdgeS002G035082P07LogP2 = N3.frac (1678358851721277217732832300565885317567655601) (15892058794190200453736790403414099551524099894961) := rfl
  have hBridge3 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt4 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge8 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge10 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge9.trans hBridge8
  have hInt11 : (15892058794190200453736790403414099551524099894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63353446306180067145920087292852070899140455889150894227283775784310632041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1678358851721277217732832300565885317567655601 : Int) * (40967778213143036123449 : Int) * (63353446306180067145920087292852070899140455889150894227283775784310632041 : Int) = (68758633199382704293074910872161328736948943928976804767954152287849 : Int) * 15892058794190200453736790403414099551524099894961 * 3986484515734408374868281 := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogP2 * (q11EdgeS002G035082P07LogY ^ 2)) = N3.frac (68758633199382704293074910872161328736948943928976804767954152287849) (63353446306180067145920087292852070899140455889150894227283775784310632041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63353446306180067145920087292852070899140455889150894227283775784310632041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63353446306180067145920087292852070899140455889150894227283775784310632041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68758633199382704293074910872161328736948943928976804767954152287849 : Int) * 63353446306180067145920087292852070899140455889150894227283775784310632041 = (68758633199382704293074910872161328736948943928976804767954152287849 : Int) * 63353446306180067145920087292852070899140455889150894227283775784310632041 := rfl
  have hBridge19 : (q11EdgeS002G035082P07LogP2 * (q11EdgeS002G035082P07LogY ^ 2)) = q11EdgeS002G035082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 2 q11EdgeS002G035082P07LogP2 q11EdgeS002G035082P07LogP3 q11EdgeS002G035082P07LogP2_exact hBridge19
theorem q11EdgeS002G035082P07LogP4_exact : (q11EdgeS002G035082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P07LogP4 := by
  have hBridge1 : q11EdgeS002G035082P07LogP4 = N3.frac (2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201) (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521) := rfl
  have hBridge2 : q11EdgeS002G035082P07LogP3 = N3.frac (68758633199382704293074910872161328736948943928976804767954152287849) (63353446306180067145920087292852070899140455889150894227283775784310632041) := rfl
  have hBridge3 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt4 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge8 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge10 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge9.trans hBridge8
  have hInt11 : (63353446306180067145920087292852070899140455889150894227283775784310632041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68758633199382704293074910872161328736948943928976804767954152287849 : Int) * (40967778213143036123449 : Int) * (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 : Int) = (2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201 : Int) * 63353446306180067145920087292852070899140455889150894227283775784310632041 * 3986484515734408374868281 := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogP3 * (q11EdgeS002G035082P07LogY ^ 2)) = N3.frac (2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201) (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201 : Int) * 252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 = (2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201 : Int) * 252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 := rfl
  have hBridge19 : (q11EdgeS002G035082P07LogP3 * (q11EdgeS002G035082P07LogY ^ 2)) = q11EdgeS002G035082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 3 q11EdgeS002G035082P07LogP3 q11EdgeS002G035082P07LogP4 q11EdgeS002G035082P07LogP3_exact hBridge19
theorem q11EdgeS002G035082P07LogP5_exact : (q11EdgeS002G035082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P07LogP5 := by
  have hBridge1 : q11EdgeS002G035082P07LogP5 = N3.frac (115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249) (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401) := rfl
  have hBridge2 : q11EdgeS002G035082P07LogP4 = N3.frac (2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201) (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521) := rfl
  have hBridge3 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt4 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge8 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge10 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge9.trans hBridge8
  have hInt11 : (252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2816888435151164206333347314727307436878022893261556662146381946016071028759653915346671201 : Int) * (40967778213143036123449 : Int) * (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 : Int) = (115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249 : Int) * 252557532717998088022897276396425377749313744738435945515016269324879606382205675224920131233191521 * 3986484515734408374868281 := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogP4 * (q11EdgeS002G035082P07LogY ^ 2)) = N3.frac (115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249) (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249 : Int) * 1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 = (115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249 : Int) * 1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 := rfl
  have hBridge19 : (q11EdgeS002G035082P07LogP4 * (q11EdgeS002G035082P07LogY ^ 2)) = q11EdgeS002G035082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 4 q11EdgeS002G035082P07LogP4 q11EdgeS002G035082P07LogP5 q11EdgeS002G035082P07LogP4_exact hBridge19
theorem q11EdgeS002G035082P07LogP6_exact : (q11EdgeS002G035082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P07LogP6 := by
  have hBridge1 : q11EdgeS002G035082P07LogP6 = N3.frac (4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801) (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681) := rfl
  have hBridge2 : q11EdgeS002G035082P07LogP5 = N3.frac (115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249) (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401) := rfl
  have hBridge3 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hInt4 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge8 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge10 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge9.trans hBridge8
  have hInt11 : (1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115401660662440445135761085090040606422839066827388686191661156273746415113219305675967121057188386470537449092249 : Int) * (40967778213143036123449 : Int) * (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 : Int) = (4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801 : Int) * 1006816693512385606867054641215945731144601406408411532421753743280771647228112846643854727257539456244600991235483621045401 * 3986484515734408374868281 := rfl
  have hBridge15 : (q11EdgeS002G035082P07LogP5 * (q11EdgeS002G035082P07LogY ^ 2)) = N3.frac (4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801) (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801 : Int) * 4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 = (4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801 : Int) * 4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 := rfl
  have hBridge19 : (q11EdgeS002G035082P07LogP5 * (q11EdgeS002G035082P07LogY ^ 2)) = q11EdgeS002G035082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07LogY ^ 2) 5 q11EdgeS002G035082P07LogP5 q11EdgeS002G035082P07LogP6 q11EdgeS002G035082P07LogP5_exact hBridge19
def q11EdgeS002G035082P07LogPositive : QI := ⟨((538431435275 : Rat) / 1099511627776), ((269215717639 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082P07LogPositive_exact : logPos q11EdgeS002G035082P07LogArgument q11EdgeS002G035082P07LogK = q11EdgeS002G035082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P07LogArgument q11EdgeS002G035082P07LogK q11EdgeS002G035082P07LogDown q11EdgeS002G035082P07LogUp q11EdgeS002G035082P07LogY q11EdgeS002G035082P07LogH0 q11EdgeS002G035082P07LogP6 q11EdgeS002G035082P07LogPositive
    q11EdgeS002G035082P07LogDown_exact q11EdgeS002G035082P07LogUp_exact q11EdgeS002G035082P07LogY_exact q11EdgeS002G035082P07LogH0_exact q11EdgeS002G035082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P07LogDown = N3.frac (897106642133) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082P07LogUp = N3.frac (448553321067) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082P07LogY = N3.frac (-202404985643) (1996618269909) := rfl
  have hBridge7 : q11EdgeS002G035082P07LogH0 = N3.frac (6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244) (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895) := rfl
  have hBridge8 : q11EdgeS002G035082P07LogP6 = N3.frac (4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801) (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (897106642133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897106642132 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1996618269909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996618269908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-202404985643 : Int) * 1 < (0 : Int) * 1996618269909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202404985642 rfl
  have hBridge16 : q11EdgeS002G035082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082P07LogY) = N3.frac (202404985643) (1996618269909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-202404985643) (1996618269909))
  have hInt18 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-202404985643 : Int) * (6173976256750373486109921554297016180719531896674663829782586105613940280818378551285642830498913988685936017523335598380244 : Int) * (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 : Int) = (-1249643575607782227290966532117343805016275546956115891908995736518200864239703298963509676299158568407068744062827338207624100874836892 : Int) * 1996618269909 * 6152768682575689819743111696319668356994786372495848253688495097826937844171800729490223333240518899272561613105733239721895 := rfl
  have hBridge22 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0) = N3.frac (-1249643575607782227290966532117343805016275546956115891908995736518200864239703298963509676299158568407068744062827338207624100874836892) (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1249643575607782227290966532117343805016275546956115891908995736518200864239703298963509676299158568407068744062827338207624100874836892 : Int) * (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 : Int) = (-2499287151215564454581933064234687610032551093912231783817991473036401728479406597927019352598317136814137488125654676415248201749673784 : Int) * 1 * 12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) = N3.frac (-2499287151215564454581933064234687610032551093912231783817991473036401728479406597927019352598317136814137488125654676415248201749673784) (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8013745205787513021802157988924049917772148368813533336328329562692329956346924630780468673055800923086013111667198635385729226327021217566154672449106271733029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202404985643 : Int) * (4727749639447253421823587247553053933226403429037065280901212189162393015785349472432728695669493605804309198758084125340773480953046801 : Int) * (8013745205787513021802157988924049917772148368813533336328329562692329956346924630780468673055800923086013111667198635385729226327021217566154672449106271733029 : Int) = (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043 : Int) * 1996618269909 * 4013659158870040794157078258726112948628995890706124792889222093938491891539852228693968239540827217254817761653251350693177368972037082552895825681 := rfl
  have hBridge32 : ((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) = N3.frac (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043) (8013745205787513021802157988924049917772148368813533336328329562692329956346924630780468673055800923086013111667198635385729226327021217566154672449106271733029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1996618269909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-202404985643 : Int) * (-202404985643 : Int) * (3986484515734408374868281 : Int) = (40967778213143036123449 : Int) * 1996618269909 * 1996618269909 := rfl
  have hBridge37 : (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) = N3.frac (40967778213143036123449) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082P07LogY ^ 2) = (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogY) := pow_two q11EdgeS002G035082P07LogY
  have hBridge39 : (q11EdgeS002G035082P07LogY ^ 2) = N3.frac (40967778213143036123449) (3986484515734408374868281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3986484515734408374868281 - (40967778213143036123449 : Int) * 1) * (3986484515734408374868281 : Int) = (3945516737521265338744832 : Int) * 1 * 3986484515734408374868281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2)) = N3.frac (3945516737521265338744832) (3986484515734408374868281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8013745205787513021802157988924049917772148368813533336328329562692329956346924630780468673055800923086013111667198635385729226327021217566154672449106271733029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3986484515734408374868281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7931390606151783789614439265316938605060891049816216268326108978790515934110125827181276867384310293616661599116040158585884042113799944142611332225486959935488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3945516737521265338744832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043 : Int) * 3986484515734408374868281 * (7931390606151783789614439265316938605060891049816216268326108978790515934110125827181276867384310293616661599116040158585884042113799944142611332225486959935488 : Int) = (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043 : Int) * 8013745205787513021802157988924049917772148368813533336328329562692329956346924630780468673055800923086013111667198635385729226327021217566154672449106271733029 * (3945516737521265338744832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))) = N3.frac (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043) (7931390606151783789614439265316938605060891049816216268326108978790515934110125827181276867384310293616661599116040158585884042113799944142611332225486959935488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7931390606151783789614439265316938605060891049816216268326108978790515934110125827181276867384310293616661599116040158585884042113799944142611332225486959935488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043 : Int) * (3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 : Int) = (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043 : Int) * 1 * 7931390606151783789614439265316938605060891049816216268326108978790515934110125827181276867384310293616661599116040158585884042113799944142611332225486959935488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2)))) = N3.frac (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043) (3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G035082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G035082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G035082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448553321067 : Int) * 1099511627776 - (897106642133 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G035082P07LogUp - q11EdgeS002G035082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897106642133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (897106642133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (897106642133 : Int) = (1 : Int) * 1099511627776 * (897106642133 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082P07LogUp - q11EdgeS002G035082P07LogDown) / q11EdgeS002G035082P07LogDown) = N3.frac (1) (897106642133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2499287151215564454581933064234687610032551093912231783817991473036401728479406597927019352598317136814137488125654676415248201749673784 : Int) * 3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 - (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043 : Int) * 12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555) * (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) = (-44374406791520461068178543815540778805715185232631977627185257085641880592260926667141466016582443258083071693052721532302654308029467624390728749998747235771661 : Int) * 12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 * 3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) = N3.frac (-44374406791520461068178543815540778805715185232631977627185257085641880592260926667141466016582443258083071693052721532302654308029467624390728749998747235771661) (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44374406791520461068178543815540778805715185232631977627185257085641880592260926667141466016582443258083071693052721532302654308029467624390728749998747235771661 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920) * (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 : Int) = (10186211749482871449860426977477082386587438736603307731522478935206033486122564032533639001000507475068310577046808980182367331392070723701772867055970342476138269734995511939 : Int) * 218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) + ((q11EdgeS002G035082P07LogK : Rat) * L2.lo)) = N3.frac (10186211749482871449860426977477082386587438736603307731522478935206033486122564032533639001000507475068310577046808980182367331392070723701772867055970342476138269734995511939) (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2499287151215564454581933064234687610032551093912231783817991473036401728479406597927019352598317136814137488125654676415248201749673784 : Int) * 3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 + (956920097896019755299985799719733768235494866722773167495663615248710758555557132337484075930297969555901504842162850819785468894816571713512078043 : Int) * 12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555) * (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) = (-44374406791415199857409981642457780367746014518126073191845752037217357594583568483700354732025320009730738916401572366770016394439291222812298927110260907186931 : Int) * 12284730362154551001837715745925918437551582945585710562564922010041048343925579011479873827144708015242999006593775321382403551206957555 * 3965695303075891894807219632658469302530445524908108134163054489395257967055062913590638433692155146808330799558020079292942021056899972071305666112743479967744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) = N3.frac (-44374406791415199857409981642457780367746014518126073191845752037217357594583568483700354732025320009730738916401572366770016394439291222812298927110260907186931) (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897106642133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44374406791415199857409981642457780367746014518126073191845752037217357594583568483700354732025320009730738916401572366770016394439291222812298927110260907186931 : Int) * 897106642133 + (1 : Int) * 218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920) * (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) = (-44374406791172070187618909236004474396416547850937630463613356379038673220982671471838626527732440342608493334646979213727314682944848309603582999436678268328691 : Int) * 218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 * 897106642133 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) + ((q11EdgeS002G035082P07LogUp - q11EdgeS002G035082P07LogDown) / q11EdgeS002G035082P07LogDown)) = N3.frac (-44374406791172070187618909236004474396416547850937630463613356379038673220982671471838626527732440342608493334646979213727314682944848309603582999436678268328691) (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44374406791172070187618909236004474396416547850937630463613356379038673220982671471838626527732440342608493334646979213727314682944848309603582999436678268328691 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920) * (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 : Int) = (10186211749516096593367215977149540888738263708898168855104467766771237469301391622734023014847670806645808390487018450134931362903407090273986761110402111456821769227278464381 : Int) * 218113241669174054214397079796215811639174503869945947378967996916739188188028460247485113853068533074458193975691104361111811158129498463921811636200891398225920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) + ((q11EdgeS002G035082P07LogUp - q11EdgeS002G035082P07LogDown) / q11EdgeS002G035082P07LogDown)) + ((q11EdgeS002G035082P07LogK : Rat) * L2.hi)) = N3.frac (10186211749516096593367215977149540888738263708898168855104467766771237469301391622734023014847670806645808390487018450134931362903407090273986761110402111456821769227278464381) (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538431435275 : Int) * 20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 ≤ (10186211749482871449860426977477082386587438736603307731522478935206033486122564032533639001000507475068310577046808980182367331392070723701772867055970342476138269734995511939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15356920086141528849667822431668279483691901876417293015221898704931228993449020410079437570461927802031113454730739974673797413398290580110129604942010594773071484104332017664 rfl
  have hInt115 : (10186211749482871449860426977477082386587438736603307731522478935206033486122564032533639001000507475068310577046808980182367331392070723701772867055970342476138269734995511939 : Int) * 1099511627776 < ((538431435275 : Int)+1) * 20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5443979578658548036928578763496955238366823849705176636855585131885481305854841231564574294492880726340525222455377613475446051846908476889249709118285597226928515895667982335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) + ((q11EdgeS002G035082P07LogK : Rat) * L2.lo))) = N3.frac (538431435275) 1099511627776 := root129_rdn_cert (538431435275 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538431435278 : Int)-1) * 20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 < (10186211749516096593367215977149540888738263708898168855104467766771237469301391622734023014847670806645808390487018450134931362903407090273986761110402111456821769227278464381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10286552376782145013310598577002172388767306653665193700776652457729454995324990212174492623466153494013320858312344590273716289788224569943253635499917038597170073982946246655 rfl
  have hInt119 : (10186211749516096593367215977149540888738263708898168855104467766771237469301391622734023014847670806645808390487018450134931362903407090273986761110402111456821769227278464381 : Int) * 1099511627776 ≤ (538431435278 : Int) * 20800899664800076886596401195165234722058725726122469652077483836816710299303861641644011864954808528371638677186117588149243465245199056999379314060296192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10514347288017931873285802618163062333291419072457275951300831379087255303978871429469519241488655034358317818873772997875527175456974487056125678560379153402829926017053753344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) + ((q11EdgeS002G035082P07LogUp - q11EdgeS002G035082P07LogDown) / q11EdgeS002G035082P07LogDown)) + ((q11EdgeS002G035082P07LogK : Rat) * L2.hi))) = N3.frac (538431435278) 1099511627776 := root129_rup_cert (538431435278 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082P07LogPositive.lo = N3.frac (538431435275) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G035082P07LogPositive.hi = N3.frac (269215717639) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538431435275 : Int) * 1099511627776 = (538431435275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) + ((q11EdgeS002G035082P07LogK : Rat) * L2.lo))) = q11EdgeS002G035082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538431435278 : Int) * 549755813888 = (269215717639 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082P07LogY * q11EdgeS002G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P07LogY) * q11EdgeS002G035082P07LogP6) / ((1 : Rat) - (q11EdgeS002G035082P07LogY ^ 2))))) + ((q11EdgeS002G035082P07LogUp - q11EdgeS002G035082P07LogDown) / q11EdgeS002G035082P07LogDown)) + ((q11EdgeS002G035082P07LogK : Rat) * L2.hi))) = q11EdgeS002G035082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082P07LogValue : QI := ⟨((538431435275 : Rat) / 1099511627776), ((269215717639 : Rat) / 549755813888)⟩
theorem q11EdgeS002G035082P07LogValue_exact : logI q11EdgeS002G035082P07LogArgument = q11EdgeS002G035082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P07LogArgument q11EdgeS002G035082P07LogK q11EdgeS002G035082P07LogPositive q11EdgeS002G035082P07LogValue q11EdgeS002G035082P07LogK_exact q11EdgeS002G035082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P07LogArgument = N3.frac (647529648510248248206099535644827853769609) (396812566326284589550507270998125625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (396812566326284589550507270998125625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396812566326284589550507270998125625390624 rfl
  have hInt7 : (0 : Int) * 396812566326284589550507270998125625390625 < (647529648510248248206099535644827853769609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647529648510248248206099535644827853769608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P07LogPositive.lo = N3.frac (538431435275) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082P07LogPositive.hi = N3.frac (269215717639) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G035082P07LogValue.lo = N3.frac (538431435275) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082P07LogValue.hi = N3.frac (269215717639) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (538431435275 : Int) * 1099511627776 = (538431435275 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082P07LogPositive.lo = q11EdgeS002G035082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269215717639 : Int) * 549755813888 = (269215717639 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G035082P07LogPositive.hi = q11EdgeS002G035082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P07AtanMagnitude : Rat := ((794587493302992142147 : Rat) / 127123420331250000000)
def q11EdgeS002G035082P07AtanReduced : Rat := ((127123420331250000000 : Rat) / 794587493302992142147)
def q11EdgeS002G035082P07AtanRatio : Rat := ((-286093811977992142147 : Rat) / 3305473393543218568588)
def q11EdgeS002G035082P07AtanDown : Rat := ((-23791106103 : Rat) / 274877906944)
def q11EdgeS002G035082P07AtanUp : Rat := ((-95164424411 : Rat) / 1099511627776)
def q11EdgeS002G035082P07AtanIndex : Nat := 1
theorem q11EdgeS002G035082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P07AtanArgument = q11EdgeS002G035082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P07AtanArgument = N3.frac (794587493302992142147) (127123420331250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127123420331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127123420331249999999 rfl
  have hInt5 : (0 : Int) * 127123420331250000000 ≤ (794587493302992142147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794587493302992142147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P07AtanMagnitude = N3.frac (794587493302992142147) (127123420331250000000) := rfl
  have hInt8 : (127123420331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127123420331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794587493302992142147 : Int) * 127123420331250000000 = (794587493302992142147 : Int) * 127123420331250000000 := rfl
  have hBridge11 : q11EdgeS002G035082P07AtanArgument = q11EdgeS002G035082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P07AtanMagnitude = q11EdgeS002G035082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P07AtanMagnitude = N3.frac (794587493302992142147) (127123420331250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127123420331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127123420331249999999 rfl
  have hInt5 : (1 : Int) * 127123420331250000000 < (794587493302992142147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667464072971742142146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127123420331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127123420331250000000 * (794587493302992142147 : Int) = (127123420331250000000 : Int) * 1 * (794587493302992142147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P07AtanMagnitude) = N3.frac (127123420331250000000) (794587493302992142147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P07AtanReduced = N3.frac (127123420331250000000) (794587493302992142147) := rfl
  have hInt14 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127123420331250000000 : Int) * 794587493302992142147 = (127123420331250000000 : Int) * 794587493302992142147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P07AtanMagnitude) = q11EdgeS002G035082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P07AtanIndex_exact : atIdx q11EdgeS002G035082P07AtanReduced = q11EdgeS002G035082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P07AtanReduced = N3.frac (127123420331250000000) (794587493302992142147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (794587493302992142147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794587493302992142146 rfl
  have hInt12 : (1 : Int) * 794587493302992142147 ≤ (127123420331250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222399869347007857853 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G035082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (794587493302992142147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794587493302992142146 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (127123420331250000000 : Int) * 8 < (3 : Int) * 794587493302992142147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1366775117258976426440 rfl
  have hBridge25 : q11EdgeS002G035082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G035082P07AtanIndex]
theorem q11EdgeS002G035082P07AtanRatio_exact : (q11EdgeS002G035082P07AtanReduced - (q11EdgeS002G035082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P07AtanReduced * ((q11EdgeS002G035082P07AtanIndex : Rat) / 4)) = q11EdgeS002G035082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P07AtanReduced = N3.frac (127123420331250000000) (794587493302992142147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G035082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G035082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G035082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3178349973211968568588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127123420331250000000 : Int) * 4 - (1 : Int) * 794587493302992142147) * (3178349973211968568588 : Int) = (-286093811977992142147 : Int) * 794587493302992142147 * 4 := rfl
  have hBridge16 : (q11EdgeS002G035082P07AtanReduced - ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-286093811977992142147) (3178349973211968568588) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127123420331250000000 : Int) * (1 : Int) * (794587493302992142147 : Int) = (31780855082812500000 : Int) * 794587493302992142147 * 4 := rfl
  have hBridge22 : (q11EdgeS002G035082P07AtanReduced * ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (31780855082812500000) (794587493302992142147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 794587493302992142147 + (31780855082812500000 : Int) * 1) * (794587493302992142147 : Int) = (826368348385804642147 : Int) * 1 * 794587493302992142147 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P07AtanReduced * ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (826368348385804642147) (794587493302992142147) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3178349973211968568588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (794587493302992142147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3305473393543218568588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (826368348385804642147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-286093811977992142147 : Int) * 794587493302992142147 * (3305473393543218568588 : Int) = (-286093811977992142147 : Int) * 3178349973211968568588 * (826368348385804642147 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P07AtanReduced - ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P07AtanReduced * ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-286093811977992142147) (3305473393543218568588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P07AtanRatio = N3.frac (-286093811977992142147) (3305473393543218568588) := rfl
  have hInt35 : (3305473393543218568588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3305473393543218568588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-286093811977992142147 : Int) * 3305473393543218568588 = (-286093811977992142147 : Int) * 3305473393543218568588 := rfl
  have hBridge38 : ((q11EdgeS002G035082P07AtanReduced - ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P07AtanReduced * ((q11EdgeS002G035082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P07AtanDown_exact : rdn q11EdgeS002G035082P07AtanRatio = q11EdgeS002G035082P07AtanDown := by
  have hBridge1 : q11EdgeS002G035082P07AtanRatio = N3.frac (-286093811977992142147) (3305473393543218568588) := rfl
  have hInt2 : 0 < (3305473393543218568588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-95164424412 : Int) * 3305473393543218568588 ≤ (-286093811977992142147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1157725825402418095184 rfl
  have hInt4 : (-286093811977992142147 : Int) * 1099511627776 < ((-95164424412 : Int)+1) * 3305473393543218568588 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147747568140800473403 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P07AtanRatio) = N3.frac (-95164424412) 1099511627776 := root129_rdn_cert (-95164424412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95164424412 : Int) * 274877906944 = (-23791106103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P07AtanRatio) = q11EdgeS002G035082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P07AtanUp_exact : rup q11EdgeS002G035082P07AtanRatio = q11EdgeS002G035082P07AtanUp := by
  have hBridge1 : q11EdgeS002G035082P07AtanRatio = N3.frac (-286093811977992142147) (3305473393543218568588) := rfl
  have hInt2 : 0 < (3305473393543218568588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-95164424411 : Int)-1) * 3305473393543218568588 < (-286093811977992142147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157725825402418095183 rfl
  have hInt4 : (-286093811977992142147 : Int) * 1099511627776 ≤ (-95164424411 : Int) * 3305473393543218568588 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2147747568140800473404 rfl
  have hBridge5 : (rup q11EdgeS002G035082P07AtanRatio) = N3.frac (-95164424411) 1099511627776 := root129_rup_cert (-95164424411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P07AtanUp = N3.frac (-95164424411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95164424411 : Int) * 1099511627776 = (-95164424411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P07AtanRatio) = q11EdgeS002G035082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P07AtanH0 : Rat := ((945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G035082P07AtanH1 : Rat := ((12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G035082P07AtanH2 : Rat := ((33037957326490659054437740606109638939454917246784183486226282099570317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G035082P07AtanH3 : Rat := ((62435245531518943858430148254315285769261237351 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G035082P07AtanH4 : Rat := ((826042350418619722991015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G035082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P07AtanP1 : Rat := ((566016729604203846609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G035082P07AtanP2 : Rat := ((320374938191838411178750132179112000798881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G035082P07AtanP3 : Rat := ((181337574762493322004582575327898432560314672724767181182844529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G035082P07AtanP4 : Rat := ((102640101021424282211623137032336827980508138691382134839431277234762347982210852161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G035082P07AtanP5 : Rat := ((58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G035082P07AtanP6 : Rat := ((32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G035082P07AtanH6_exact : hsum (-q11EdgeS002G035082P07AtanDown ^ 2) 6 0 = q11EdgeS002G035082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge8 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (-566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P07AtanH5_exact : hsum (-q11EdgeS002G035082P07AtanDown ^ 2) 5 1 = q11EdgeS002G035082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge8 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (-566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-566016729604203846609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH6)) = q11EdgeS002G035082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P07AtanDown ^ 2) 5 0 q11EdgeS002G035082P07AtanH6 q11EdgeS002G035082P07AtanH5 q11EdgeS002G035082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2273ebb5f41c8c3 : q11EdgeS002G035082P07AtanH4 = N3.frac (826042350418619722991015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanH4_exact : hsum (-q11EdgeS002G035082P07AtanDown ^ 2) 4 2 = q11EdgeS002G035082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge8 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (-566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P07AtanH4 = N3.frac (826042350418619722991015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2273ebb5f41c8c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-566016729604203846609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-566016729604203846609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH5) = N3.frac (-566016729604203846609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-566016729604203846609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826042350418619722991015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH5)) = N3.frac (826042350418619722991015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826042350418619722991015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826042350418619722991015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH5)) = q11EdgeS002G035082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P07AtanDown ^ 2) 4 1 q11EdgeS002G035082P07AtanH5 q11EdgeS002G035082P07AtanH4 q11EdgeS002G035082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7face4c89201572f : q11EdgeS002G035082P07AtanH3 = N3.frac (62435245531518943858430148254315285769261237351) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanH3_exact : hsum (-q11EdgeS002G035082P07AtanDown ^ 2) 3 3 = q11EdgeS002G035082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge8 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (-566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P07AtanH3 = N3.frac (62435245531518943858430148254315285769261237351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7face4c89201572f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P07AtanH4 = N3.frac (826042350418619722991015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2273ebb5f41c8c3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-566016729604203846609 : Int) * (826042350418619722991015 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-51950421077612986876347771637500033082802015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH4) = N3.frac (-51950421077612986876347771637500033082802015) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-51950421077612986876347771637500033082802015 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62435245531518943858430148254315285769261237351 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH4)) = N3.frac (62435245531518943858430148254315285769261237351) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62435245531518943858430148254315285769261237351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62435245531518943858430148254315285769261237351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH4)) = q11EdgeS002G035082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P07AtanDown ^ 2) 3 2 q11EdgeS002G035082P07AtanH4 q11EdgeS002G035082P07AtanH3 q11EdgeS002G035082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_33a87ab6ef1d78f5 : q11EdgeS002G035082P07AtanH2 = N3.frac (33037957326490659054437740606109638939454917246784183486226282099570317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanH2_exact : hsum (-q11EdgeS002G035082P07AtanDown ^ 2) 2 4 = q11EdgeS002G035082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge8 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (-566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P07AtanH2 = N3.frac (33037957326490659054437740606109638939454917246784183486226282099570317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33a87ab6ef1d78f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P07AtanH3 = N3.frac (62435245531518943858430148254315285769261237351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7face4c89201572f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-566016729604203846609 : Int) * (62435245531518943858430148254315285769261237351 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-35339393487785834518404396219709210093208936357160362098673145492759 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH3) = N3.frac (-35339393487785834518404396219709210093208936357160362098673145492759) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-35339393487785834518404396219709210093208936357160362098673145492759 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33037957326490659054437740606109638939454917246784183486226282099570317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH3)) = N3.frac (33037957326490659054437740606109638939454917246784183486226282099570317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33037957326490659054437740606109638939454917246784183486226282099570317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33037957326490659054437740606109638939454917246784183486226282099570317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH3)) = q11EdgeS002G035082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P07AtanDown ^ 2) 2 3 q11EdgeS002G035082P07AtanH3 q11EdgeS002G035082P07AtanH2 q11EdgeS002G035082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf919bafe35bbdea : q11EdgeS002G035082P07AtanH1 = N3.frac (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanH1_exact : hsum (-q11EdgeS002G035082P07AtanDown ^ 2) 1 5 = q11EdgeS002G035082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge8 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (-566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P07AtanH1 = N3.frac (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf919bafe35bbdea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P07AtanH2 = N3.frac (33037957326490659054437740606109638939454917246784183486226282099570317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33a87ab6ef1d78f5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-566016729604203846609 : Int) * (33037957326490659054437740606109638939454917246784183486226282099570317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-18700036558743488787816732767619472853795700277001261564056396145469218547786239277477505053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH2) = N3.frac (-18700036558743488787816732767619472853795700277001261564056396145469218547786239277477505053) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-18700036558743488787816732767619472853795700277001261564056396145469218547786239277477505053 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH2)) = N3.frac (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH2)) = q11EdgeS002G035082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P07AtanDown ^ 2) 1 4 q11EdgeS002G035082P07AtanH2 q11EdgeS002G035082P07AtanH1 q11EdgeS002G035082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ff3526d8721a4a6 : q11EdgeS002G035082P07AtanH0 = N3.frac (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanH0_exact : hsum (-q11EdgeS002G035082P07AtanDown ^ 2) 0 6 = q11EdgeS002G035082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge8 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (-566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P07AtanH0 = N3.frac (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6ff3526d8721a4a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P07AtanH1 = N3.frac (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf919bafe35bbdea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-566016729604203846609 : Int) * (12492041504544203825050175242298911053515658204151163519226455979586581150898795392257295321001 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2356901492827362804669692051964486409533139156567255045485769744615888555449871030299377559215431291373433873445203 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH1) = N3.frac (-2356901492827362804669692051964486409533139156567255045485769744615888555449871030299377559215431291373433873445203) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2356901492827362804669692051964486409533139156567255045485769744615888555449871030299377559215431291373433873445203 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH1)) = N3.frac (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P07AtanDown ^ 2)) * q11EdgeS002G035082P07AtanH1)) = q11EdgeS002G035082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P07AtanDown ^ 2) 0 5 q11EdgeS002G035082P07AtanH1 q11EdgeS002G035082P07AtanH0 q11EdgeS002G035082P07AtanH1_exact hBridge33
theorem q11EdgeS002G035082P07AtanP0_exact : (q11EdgeS002G035082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d0985d5b4bc07fca : q11EdgeS002G035082P07AtanP1 = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanP1_exact : (q11EdgeS002G035082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P07AtanP1 = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d0985d5b4bc07fca
  have hBridge2 : q11EdgeS002G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge10 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (566016729604203846609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07AtanP0 * (q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566016729604203846609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (566016729604203846609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P07AtanP0 * (q11EdgeS002G035082P07AtanDown ^ 2)) = q11EdgeS002G035082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07AtanDown ^ 2) 0 q11EdgeS002G035082P07AtanP0 q11EdgeS002G035082P07AtanP1 q11EdgeS002G035082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c308e057baa4e88c : q11EdgeS002G035082P07AtanP2 = N3.frac (320374938191838411178750132179112000798881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanP2_exact : (q11EdgeS002G035082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P07AtanP2 = N3.frac (320374938191838411178750132179112000798881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c308e057baa4e88c
  have hBridge2 : q11EdgeS002G035082P07AtanP1 = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d0985d5b4bc07fca
  have hBridge3 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge10 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (566016729604203846609 : Int) * (566016729604203846609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (320374938191838411178750132179112000798881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07AtanP1 * (q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (320374938191838411178750132179112000798881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320374938191838411178750132179112000798881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (320374938191838411178750132179112000798881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P07AtanP1 * (q11EdgeS002G035082P07AtanDown ^ 2)) = q11EdgeS002G035082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07AtanDown ^ 2) 1 q11EdgeS002G035082P07AtanP1 q11EdgeS002G035082P07AtanP2 q11EdgeS002G035082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6dd702a8dc12a5d6 : q11EdgeS002G035082P07AtanP3 = N3.frac (181337574762493322004582575327898432560314672724767181182844529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanP3_exact : (q11EdgeS002G035082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P07AtanP3 = N3.frac (181337574762493322004582575327898432560314672724767181182844529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dd702a8dc12a5d6
  have hBridge2 : q11EdgeS002G035082P07AtanP2 = N3.frac (320374938191838411178750132179112000798881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c308e057baa4e88c
  have hBridge3 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge10 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320374938191838411178750132179112000798881 : Int) * (566016729604203846609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (181337574762493322004582575327898432560314672724767181182844529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07AtanP2 * (q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (181337574762493322004582575327898432560314672724767181182844529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181337574762493322004582575327898432560314672724767181182844529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (181337574762493322004582575327898432560314672724767181182844529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P07AtanP2 * (q11EdgeS002G035082P07AtanDown ^ 2)) = q11EdgeS002G035082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07AtanDown ^ 2) 2 q11EdgeS002G035082P07AtanP2 q11EdgeS002G035082P07AtanP3 q11EdgeS002G035082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_455a7c294c004912 : q11EdgeS002G035082P07AtanP4 = N3.frac (102640101021424282211623137032336827980508138691382134839431277234762347982210852161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanP4_exact : (q11EdgeS002G035082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P07AtanP4 = N3.frac (102640101021424282211623137032336827980508138691382134839431277234762347982210852161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_455a7c294c004912
  have hBridge2 : q11EdgeS002G035082P07AtanP3 = N3.frac (181337574762493322004582575327898432560314672724767181182844529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6dd702a8dc12a5d6
  have hBridge3 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge10 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181337574762493322004582575327898432560314672724767181182844529 : Int) * (566016729604203846609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (102640101021424282211623137032336827980508138691382134839431277234762347982210852161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07AtanP3 * (q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (102640101021424282211623137032336827980508138691382134839431277234762347982210852161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102640101021424282211623137032336827980508138691382134839431277234762347982210852161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (102640101021424282211623137032336827980508138691382134839431277234762347982210852161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P07AtanP3 * (q11EdgeS002G035082P07AtanDown ^ 2)) = q11EdgeS002G035082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07AtanDown ^ 2) 3 q11EdgeS002G035082P07AtanP3 q11EdgeS002G035082P07AtanP4 q11EdgeS002G035082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6a82ca18af628375 : q11EdgeS002G035082P07AtanP5 = N3.frac (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanP5_exact : (q11EdgeS002G035082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P07AtanP5 = N3.frac (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a82ca18af628375
  have hBridge2 : q11EdgeS002G035082P07AtanP4 = N3.frac (102640101021424282211623137032336827980508138691382134839431277234762347982210852161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_455a7c294c004912
  have hBridge3 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge10 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102640101021424282211623137032336827980508138691382134839431277234762347982210852161 : Int) * (566016729604203846609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07AtanP4 * (q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P07AtanP4 * (q11EdgeS002G035082P07AtanDown ^ 2)) = q11EdgeS002G035082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07AtanDown ^ 2) 4 q11EdgeS002G035082P07AtanP4 q11EdgeS002G035082P07AtanP5 q11EdgeS002G035082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5075b96c2f333e8d : q11EdgeS002G035082P07AtanP6 = N3.frac (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanP6_exact : (q11EdgeS002G035082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P07AtanP6 = N3.frac (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5075b96c2f333e8d
  have hBridge2 : q11EdgeS002G035082P07AtanP5 = N3.frac (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a82ca18af628375
  have hBridge3 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23791106103 : Int) * (-23791106103 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566016729604203846609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P07AtanDown ^ 2) = (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanDown) := pow_two q11EdgeS002G035082P07AtanDown
  have hBridge10 : (q11EdgeS002G035082P07AtanDown ^ 2) = N3.frac (566016729604203846609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58096014306391674992076715035861531764164320705931015122615781149439039572400040111284207748780020172049 : Int) * (566016729604203846609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P07AtanP5 * (q11EdgeS002G035082P07AtanDown ^ 2)) = N3.frac (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P07AtanP5 * (q11EdgeS002G035082P07AtanDown ^ 2)) = q11EdgeS002G035082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P07AtanDown ^ 2) 5 q11EdgeS002G035082P07AtanP5 q11EdgeS002G035082P07AtanP6 q11EdgeS002G035082P07AtanP5_exact hBridge19
def q11EdgeS002G035082P07AtanSeries : QI := ⟨((-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783 : Rat) / (5005 * 2 ^ 494)), ((-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G035082P07AtanShifted : QI := ⟨((3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049 : Rat) / (477313995361328125 * 2 ^ 494)), ((3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G035082P07AtanPositive : QI := ⟨((34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577 : Rat) / (477313995361328125 * 2 ^ 494)), ((34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G035082P07AtanValue : QI := ⟨((97042487087 : Rat) / 68719476736), ((776339896697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0fae1c8f9d56586e : q11EdgeS002G035082P07AtanSeries.lo = N3.frac (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb1996bb208cd980 : q11EdgeS002G035082P07AtanSeries.hi = N3.frac (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanSeries_exact : atser q11EdgeS002G035082P07AtanRatio = q11EdgeS002G035082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P07AtanRatio q11EdgeS002G035082P07AtanDown q11EdgeS002G035082P07AtanUp q11EdgeS002G035082P07AtanH0 q11EdgeS002G035082P07AtanP6 q11EdgeS002G035082P07AtanSeries
    q11EdgeS002G035082P07AtanDown_exact q11EdgeS002G035082P07AtanUp_exact q11EdgeS002G035082P07AtanH0_exact q11EdgeS002G035082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P07AtanDown = N3.frac (-23791106103) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G035082P07AtanUp = N3.frac (-95164424411) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P07AtanH0 = N3.frac (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6ff3526d8721a4a6
  have hBridge7 : q11EdgeS002G035082P07AtanP6 = N3.frac (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5075b96c2f333e8d
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23791106103 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23791106102 rfl
  have hBridge11 : q11EdgeS002G035082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-23791106103 : Int) * (945753872607914793240794710357741220775198087039007555402020040295046791571201759306856404198952851315536052143312557 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-22500530730538046163575054182162174470879485599587657850388109599191793643620187134889688447682342007142301348863289605479235371 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanH0) = N3.frac (-22500530730538046163575054182162174470879485599587657850388109599191793643620187134889688447682342007142301348863289605479235371) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G035082P07AtanDown) = N3.frac (23791106103) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23791106103) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23791106103 : Int) * (32883316020742854988419708286850762727970173096676964470229544027665950124129808555456558044704731506985164722637619785231841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (782330460467973011908636116148774855787616113962317738427192266727510586843478295887944132048748484588811139563204178329822801685025623 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G035082P07AtanDown) * q11EdgeS002G035082P07AtanP6) = N3.frac (782330460467973011908636116148774855787616113962317738427192266727510586843478295887944132048748484588811139563204178329822801685025623) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (782330460467973011908636116148774855787616113962317738427192266727510586843478295887944132048748484588811139563204178329822801685025623 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (782330460467973011908636116148774855787616113962317738427192266727510586843478295887944132048748484588811139563204178329822801685025623 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G035082P07AtanDown) * q11EdgeS002G035082P07AtanP6) / (13 : Rat)) = N3.frac (782330460467973011908636116148774855787616113962317738427192266727510586843478295887944132048748484588811139563204178329822801685025623) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-22500530730538046163575054182162174470879485599587657850388109599191793643620187134889688447682342007142301348863289605479235371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (782330460467973011908636116148774855787616113962317738427192266727510586843478295887944132048748484588811139563204178329822801685025623 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanH0) - (((-q11EdgeS002G035082P07AtanDown) * q11EdgeS002G035082P07AtanP6) / (13 : Rat))) = N3.frac (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-22500530730538046163575054182162174470879485599587657850388109599191793643620187134889688447682342007142301348863289605479235371 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (782330460467973011908636116148774855787616113962317738427192266727510586843478295887944132048748484588811139563204178329822801685025623 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-22101196451083333754658801286903095297915785403558216290665696623247647004469312068969053497809661099083445347421454972092686719709661097951778448108073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanH0) + (((-q11EdgeS002G035082P07AtanDown) * q11EdgeS002G035082P07AtanP6) / (13 : Rat))) = N3.frac (-22101196451083333754658801286903095297915785403558216290665696623247647004469312068969053497809661099083445347421454972092686719709661097951778448108073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-95164424411 : Int) * 274877906944 - (-23791106103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G035082P07AtanUp - q11EdgeS002G035082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-22101196451083333754658801286903095297915785403558216290665696623247647004469312068969053497809661099083445347421454972092686719709661097951778448108073 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanH0) + (((-q11EdgeS002G035082P07AtanDown) * q11EdgeS002G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P07AtanUp - q11EdgeS002G035082P07AtanDown)) = N3.frac (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G035082P07AtanSeries.lo = N3.frac (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fae1c8f9d56586e
  have hBridge53 : q11EdgeS002G035082P07AtanSeries.hi = N3.frac (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb1996bb208cd980
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanH0) - (((-q11EdgeS002G035082P07AtanDown) * q11EdgeS002G035082P07AtanP6) / (13 : Rat))) = q11EdgeS002G035082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G035082P07AtanDown * q11EdgeS002G035082P07AtanH0) + (((-q11EdgeS002G035082P07AtanDown) * q11EdgeS002G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P07AtanUp - q11EdgeS002G035082P07AtanDown)) = q11EdgeS002G035082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d97b24c79fda52ff : q11EdgeS002G035082P07AtanShifted.lo = N3.frac (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dab77485177f5a10 : q11EdgeS002G035082P07AtanShifted.hi = N3.frac (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanShifted_exact : atanS q11EdgeS002G035082P07AtanReduced = q11EdgeS002G035082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P07AtanReduced q11EdgeS002G035082P07AtanRatio q11EdgeS002G035082P07AtanIndex q11EdgeS002G035082P07AtanSeries q11EdgeS002G035082P07AtanShifted
    q11EdgeS002G035082P07AtanIndex_exact q11EdgeS002G035082P07AtanRatio_exact q11EdgeS002G035082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G035082P07AtanSeries.lo = N3.frac (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fae1c8f9d56586e
  have hBridge9 : q11EdgeS002G035082P07AtanSeries.hi = N3.frac (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cb1996bb208cd980
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-22101196451083936149113361626122264947725219960197172755073447607906235942514692252120922976097494816065122883754588356670150386926975061509075917837783 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G035082P07AtanSeries.lo) = N3.frac (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-22101196450850512774492432487722335895773099791114057890010334902178280063867769692200569875009815581718812602101031521171767537593991294358100601498153 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G035082P07AtanSeries.hi) = N3.frac (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G035082P07AtanShifted.lo = N3.frac (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d97b24c79fda52ff
  have hBridge21 : q11EdgeS002G035082P07AtanShifted.hi = N3.frac (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dab77485177f5a10
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G035082P07AtanSeries.lo) = q11EdgeS002G035082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G035082P07AtanSeries.hi) = q11EdgeS002G035082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G035082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_82281a31bcb3496a : q11EdgeS002G035082P07AtanPositive.lo = N3.frac (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99000c2d109c3316 : q11EdgeS002G035082P07AtanPositive.hi = N3.frac (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P07AtanPositive_exact : atanP q11EdgeS002G035082P07AtanMagnitude = q11EdgeS002G035082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P07AtanMagnitude q11EdgeS002G035082P07AtanReduced q11EdgeS002G035082P07AtanShifted q11EdgeS002G035082P07AtanPositive
    q11EdgeS002G035082P07AtanReduced_exact q11EdgeS002G035082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P07AtanMagnitude = N3.frac (794587493302992142147) (127123420331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127123420331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127123420331249999999 rfl
  have hInt7 : (1 : Int) * 127123420331250000000 < (794587493302992142147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667464072971742142146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P07AtanShifted.lo = N3.frac (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d97b24c79fda52ff
  have hBridge24 : q11EdgeS002G035082P07AtanShifted.hi = N3.frac (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dab77485177f5a10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3872941816587432290773344063436657026431243466737662107933810672927804059213151580302988973995132858807840272115962264340451991249708367218819784556909665589565548583 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P07AtanShifted.hi) = N3.frac (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3872941816565171303002032504888093546882896888129859092705110333062894030671868583127615989330063482439697024079443663630750098418639378465762237667484398631591385049 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P07AtanShifted.lo) = N3.frac (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P07AtanPositive.lo = N3.frac (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82281a31bcb3496a
  have hBridge46 : q11EdgeS002G035082P07AtanPositive.hi = N3.frac (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99000c2d109c3316
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P07AtanShifted.hi) = q11EdgeS002G035082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P07AtanShifted.lo) = q11EdgeS002G035082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P07AtanValue_exact : atanI q11EdgeS002G035082P07AtanArgument = q11EdgeS002G035082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P07AtanArgument q11EdgeS002G035082P07AtanMagnitude q11EdgeS002G035082P07AtanPositive q11EdgeS002G035082P07AtanValue
    q11EdgeS002G035082P07AtanMagnitude_exact q11EdgeS002G035082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P07AtanArgument = N3.frac (794587493302992142147) (127123420331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127123420331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127123420331249999999 rfl
  have hInt7 : (0 : Int) * 127123420331250000000 ≤ (794587493302992142147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794587493302992142147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P07AtanPositive.lo = N3.frac (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82281a31bcb3496a
  have hBridge10 : q11EdgeS002G035082P07AtanPositive.hi = N3.frac (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_99000c2d109c3316
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1552679793392 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20857424012856023339215383373395767163999474800766198170049027006932862532853328759799423533569961062918764129980429998021467954558093413949842442857516167019733450752 rfl
  have hInt13 : (34474986208175597075913544187380202207162420460731204925600408735558842278734266136889922378884151879836582196092398895107094172050521234189396526279655405330101999577 : Int) * 1099511627776 < ((1552679793392 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3555625197037009657761013712721103711425109111793459033154223903887427393385619566297657788043753492792069917304945232590590042746340754734504949142483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P07AtanPositive.lo) = N3.frac (1552679793392) 1099511627776 := root129_rdn_cert (1552679793392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1552679793394 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20920589837511549895138942598683918455081243793544220428767283232338109698035598883764463628249377911234915952298390690253104136328275489606500970086837324190995972095 rfl
  have hInt17 : (34474986208197858063806920991978230851695649024769592295206231994986550593291565388619396813180415997835210850736986068595350235118017099095514363155602843131497900071 : Int) * 1099511627776 ≤ (1552679793394 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3492459372381483101837454487432952420343340119015436774435967678482180228203349442332617693364336644475918094986984540358953860976158679077846421913162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS002G035082P07AtanPositive.hi) = N3.frac (1552679793394) 1099511627776 := root129_rup_cert (1552679793394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P07AtanValue.lo = N3.frac (97042487087) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G035082P07AtanValue.hi = N3.frac (776339896697) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1552679793392 : Int) * 68719476736 = (97042487087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P07AtanPositive.lo) = q11EdgeS002G035082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1552679793394 : Int) * 549755813888 = (776339896697 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P07AtanPositive.hi) = q11EdgeS002G035082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P07 : EV := ⟨⟨((-45874178115 : Rat) / 68719476736), ((-733986849837 : Rat) / 1099511627776)⟩, ⟨((538431435275 : Rat) / 2199023255552), ((269215717639 : Rat) / 1099511627776)⟩, ⟨((97042487087 : Rat) / 68719476736), ((776339896697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G035082P07AtU_exact : edge q11EdgeS002G035082P07U q11EdgeS002G035082Y = q11EdgeS002G035082P07 := by
  refine q11Edge082_exact q11EdgeS002G035082P07U q11EdgeS002G035082Y q11EdgeS002G035082P07LogArgument q11EdgeS002G035082P07AtanArgument q11EdgeS002G035082P07LogValue q11EdgeS002G035082P07AtanValue q11EdgeS002G035082P07
    q11EdgeS002G035082P07LogArgument_exact q11EdgeS002G035082P07AtanArgument_exact q11EdgeS002G035082P07LogValue_exact q11EdgeS002G035082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P07U = N3.frac (794587493302992142147) (629930604373437780625) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (629930604373437780625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629930604373437780624 rfl
  have hInt18 : (0 : Int) * 629930604373437780625 ≤ (794587493302992142147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794587493302992142147 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P07LogValue.lo = N3.frac (538431435275) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082P07LogValue.hi = N3.frac (269215717639) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (538431435275 : Int) * (2199023255552 : Int) = (538431435275 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.lo) = N3.frac (538431435275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (269215717639 : Int) * (1099511627776 : Int) = (269215717639 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.hi) = N3.frac (269215717639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P07AtanValue.lo = N3.frac (97042487087) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G035082P07AtanValue.hi = N3.frac (776339896697) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((538431435275 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660591820277 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1660591820277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385232048401116077504101089280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (794587493302992142147 : Int) * (-1660591820277 : Int) * (1385232048401116077504101089280000 : Int) = (-1319485491873354268418514260914719 : Int) * 629930604373437780625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1319485491873354268418514260914719) (1385232048401116077504101089280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541106268906685967775039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (97042487087 : Int) * (541106268906685967775039488 : Int) = (154204660949382517344609375 : Int) * 1007888966997500449 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.lo) = N3.frac (154204660949382517344609375) (541106268906685967775039488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385232048401116077504101089280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541106268906685967775039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385232048401116077504101089280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1319485491873354268418514260914719 : Int) * 541106268906685967775039488 + (154204660949382517344609375 : Int) * 1385232048401116077504101089280000) * (1385232048401116077504101089280000 : Int) = (-924721559842935024016314260914719 : Int) * 1385232048401116077504101089280000 * 541106268906685967775039488 := rfl
  have hBridge57 : ((q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.lo)) = N3.frac (-924721559842935024016314260914719) (1385232048401116077504101089280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((269215717639 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830295910137 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.hi) - (1 : Rat)) = N3.frac (-830295910137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (629930604373437780625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (794587493302992142147 : Int) * (-830295910137 : Int) * (692616024200558038752050544640000 : Int) = (-659742745935485252969302642244139 : Int) * 629930604373437780625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.hi) - (1 : Rat))) = N3.frac (-659742745935485252969302642244139) (692616024200558038752050544640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (776339896697 : Int) * (4328850151253487742200315904 : Int) = (1233637287596649181511015625 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.hi) = N3.frac (1233637287596649181511015625) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-659742745935485252969302642244139 : Int) * 4328850151253487742200315904 + (1233637287596649181511015625 : Int) * 692616024200558038752050544640000) * (692616024200558038752050544640000 : Int) = (-462360779920021383927540142244139 : Int) * 692616024200558038752050544640000 * 4328850151253487742200315904 := rfl
  have hBridge77 : ((q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.hi)) = N3.frac (-462360779920021383927540142244139) (692616024200558038752050544640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385232048401116077504101089280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-733986849840 : Int) * 1385232048401116077504101089280000 ≤ (-924721559842935024016314260914719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 878315317833102003234731307565056 rfl
  have hInt80 : (-924721559842935024016314260914719 : Int) * 1099511627776 < ((-733986849840 : Int)+1) * 1385232048401116077504101089280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506916730568014074269369781714943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.lo))) = N3.frac (-733986849840) 1099511627776 := root129_rdn_cert (-733986849840 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692616024200558038752050544640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-733986849837 : Int)-1) * 692616024200558038752050544640000 < (-462360779920021383927540142244139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643960250407202188829942282715135 rfl
  have hInt84 : (-462360779920021383927540142244139 : Int) * 1099511627776 ≤ (-733986849837 : Int) * 692616024200558038752050544640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48655773793355849922108261924864 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.hi))) = N3.frac (-733986849837) 1099511627776 := root129_rup_cert (-733986849837 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P07.g.lo = N3.frac (-45874178115) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-733986849840 : Int) * 68719476736 = (-45874178115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.lo))) = q11EdgeS002G035082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P07.g.hi = N3.frac (-733986849837) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-733986849837 : Int) * 1099511627776 = (-733986849837 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P07AtanValue.hi))) = q11EdgeS002G035082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P07.l.lo = N3.frac (538431435275) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (538431435275 : Int) * 2199023255552 = (538431435275 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.lo) = q11EdgeS002G035082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P07.l.hi = N3.frac (269215717639) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (269215717639 : Int) * 1099511627776 = (269215717639 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P07LogValue.hi) = q11EdgeS002G035082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P07.a.lo = N3.frac (97042487087) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (97042487087 : Int) * 68719476736 = (97042487087 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G035082P07AtanValue.lo = q11EdgeS002G035082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P07.a.hi = N3.frac (776339896697) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (776339896697 : Int) * 549755813888 = (776339896697 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G035082P07AtanValue.hi = q11EdgeS002G035082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P07_exact : edge (q11EdgeS002G035082X - pinnedEdge 7) q11EdgeS002G035082Y = q11EdgeS002G035082P07 := by
  rw [q11EdgeS002G035082P07U_exact]
  exact q11EdgeS002G035082P07AtU_exact

end Li2Lean.P0.Q11Data
end
