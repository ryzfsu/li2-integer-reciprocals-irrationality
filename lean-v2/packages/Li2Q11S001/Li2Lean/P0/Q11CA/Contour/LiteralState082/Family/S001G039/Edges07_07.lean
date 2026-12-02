/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G039.Coordinates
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
def q11EdgeS001G039082P07U : Rat := ((797904361217754891883 : Rat) / 627329547351195975625)
def q11EdgeS001G039082P07LogArgument : Rat := ((644286606690567736631889658964977019285689 : Rat) / 393542360979856433717447197045195594140625)
def q11EdgeS001G039082P07AtanArgument : Rat := ((797904361217754891883 : Rat) / 87379843443750000000)
theorem q11EdgeS001G039082P07U_exact : q11EdgeS001G039082X - pinnedEdge 7 = q11EdgeS001G039082P07U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (36 : Int) * 5018636378809567805000) * (627329547351195975625 : Int) = (797904361217754891883 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 7) = N3.frac (797904361217754891883) (627329547351195975625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P07U = N3.frac (797904361217754891883) (627329547351195975625) := rfl
  have hInt9 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (797904361217754891883 : Int) * 627329547351195975625 = (797904361217754891883 : Int) * 627329547351195975625 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 7) = q11EdgeS001G039082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P07LogArgument_exact : q11EdgeS001G039082P07U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P07LogArgument := by
  have hBridge1 : q11EdgeS001G039082P07U = N3.frac (797904361217754891883) (627329547351195975625) := rfl
  have hInt2 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (797904361217754891883 : Int) * (797904361217754891883 : Int) * (393542360979856433717447197045195594140625 : Int) = (636651369650313476772475596464977019285689 : Int) * 627329547351195975625 * 627329547351195975625 := rfl
  have hBridge6 : (q11EdgeS001G039082P07U * q11EdgeS001G039082P07U) = N3.frac (636651369650313476772475596464977019285689) (393542360979856433717447197045195594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07U ^ 2) = (q11EdgeS001G039082P07U * q11EdgeS001G039082P07U) := pow_two q11EdgeS001G039082P07U
  have hBridge8 : (q11EdgeS001G039082P07U ^ 2) = N3.frac (636651369650313476772475596464977019285689) (393542360979856433717447197045195594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((636651369650313476772475596464977019285689 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 393542360979856433717447197045195594140625) * (393542360979856433717447197045195594140625 : Int) = (644286606690567736631889658964977019285689 : Int) * 393542360979856433717447197045195594140625 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P07U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (644286606690567736631889658964977019285689) (393542360979856433717447197045195594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P07LogArgument = N3.frac (644286606690567736631889658964977019285689) (393542360979856433717447197045195594140625) := rfl
  have hInt23 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644286606690567736631889658964977019285689 : Int) * 393542360979856433717447197045195594140625 = (644286606690567736631889658964977019285689 : Int) * 393542360979856433717447197045195594140625 := rfl
  have hBridge26 : ((q11EdgeS001G039082P07U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P07AtanArgument_exact : q11EdgeS001G039082P07U / q11EdgeS001G039082Y = q11EdgeS001G039082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P07U = N3.frac (797904361217754891883) (627329547351195975625) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87379843443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (797904361217754891883 : Int) * 1003727275761913561 * (87379843443750000000 : Int) = (797904361217754891883 : Int) * 627329547351195975625 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P07U / q11EdgeS001G039082Y) = N3.frac (797904361217754891883) (87379843443750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P07AtanArgument = N3.frac (797904361217754891883) (87379843443750000000) := rfl
  have hInt10 : (87379843443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87379843443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (797904361217754891883 : Int) * 87379843443750000000 = (797904361217754891883 : Int) * 87379843443750000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P07U / q11EdgeS001G039082Y) = q11EdgeS001G039082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P07LogK : Int := 1
def q11EdgeS001G039082P07LogDown : Rat := ((450015478583 : Rat) / 549755813888)
def q11EdgeS001G039082P07LogUp : Rat := ((900030957167 : Rat) / 1099511627776)
def q11EdgeS001G039082P07LogY : Rat := ((-99740335305 : Rat) / 999771292471)
theorem q11EdgeS001G039082P07LogK_exact : logRed q11EdgeS001G039082P07LogArgument = q11EdgeS001G039082P07LogK := by
  have hBridge1 : q11EdgeS001G039082P07LogArgument = N3.frac (644286606690567736631889658964977019285689) (393542360979856433717447197045195594140625) := rfl
  have hInt2 : (393542360979856433717447197045195594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (140261070792347572392567041161252207694209 : Int) * 644286606690567736631889658964977019285689 + (-229627959558367960310819925759736278849720 : Int) * 393542360979856433717447197045195594140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P07LogArgument.num = (644286606690567736631889658964977019285689 : Int) ∧ q11EdgeS001G039082P07LogArgument.den = (393542360979856433717447197045195594140625 : Nat) := N3.canonical hInt2 (140261070792347572392567041161252207694209) (-229627959558367960310819925759736278849720) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 644286606690567736631889658964977019285689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (644286606690567736631889658964977019285689 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 644286606690567736631889658964977019285689 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393542360979856433717447197045195594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393542360979856433717447197045195594140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393542360979856433717447197045195594140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (644286606690567736631889658964977019285689 : Int) * 1 * (393542360979856433717447197045195594140625 : Int) = (644286606690567736631889658964977019285689 : Int) * 393542360979856433717447197045195594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P07LogArgument / pow2z (0 : Int)) = N3.frac (644286606690567736631889658964977019285689) (393542360979856433717447197045195594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (393542360979856433717447197045195594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393542360979856433717447197045195594140624 rfl
  have hInt41 : (4 : Int) * 393542360979856433717447197045195594140625 < (644286606690567736631889658964977019285689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358690376152277475025880188714148681294566 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 644286606690567736631889658964977019285689 : Int) - (Nat.log2 393542360979856433717447197045195594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G039082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G039082P07LogDown_exact : rdn (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK) = q11EdgeS001G039082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogArgument = N3.frac (644286606690567736631889658964977019285689) (393542360979856433717447197045195594140625) := rfl
  have hInt10 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787084721959712867434894394090391188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644286606690567736631889658964977019285689 : Int) * 1 * (787084721959712867434894394090391188281250 : Int) = (644286606690567736631889658964977019285689 : Int) * 393542360979856433717447197045195594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK) = N3.frac (644286606690567736631889658964977019285689) (787084721959712867434894394090391188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (787084721959712867434894394090391188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900030957166 : Int) * 787084721959712867434894394090391188281250 ≤ (644286606690567736631889658964977019285689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486273081762589938100998737094897260760164 rfl
  have hInt18 : (644286606690567736631889658964977019285689 : Int) * 1099511627776 < ((900030957166 : Int)+1) * 787084721959712867434894394090391188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300811640197122929333895656995493927521085 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK)) = N3.frac (900030957166) 1099511627776 := root129_rdn_cert (900030957166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P07LogDown = N3.frac (450015478583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900030957166 : Int) * 549755813888 = (450015478583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK)) = q11EdgeS001G039082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P07LogUp_exact : rup (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK) = q11EdgeS001G039082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogArgument = N3.frac (644286606690567736631889658964977019285689) (393542360979856433717447197045195594140625) := rfl
  have hInt10 : (393542360979856433717447197045195594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787084721959712867434894394090391188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644286606690567736631889658964977019285689 : Int) * 1 * (787084721959712867434894394090391188281250 : Int) = (644286606690567736631889658964977019285689 : Int) * 393542360979856433717447197045195594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK) = N3.frac (644286606690567736631889658964977019285689) (787084721959712867434894394090391188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (787084721959712867434894394090391188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900030957167 : Int)-1) * 787084721959712867434894394090391188281250 < (644286606690567736631889658964977019285689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486273081762589938100998737094897260760163 rfl
  have hInt18 : (644286606690567736631889658964977019285689 : Int) * 1099511627776 ≤ (900030957167 : Int) * 787084721959712867434894394090391188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300811640197122929333895656995493927521086 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK)) = N3.frac (900030957167) 1099511627776 := root129_rup_cert (900030957167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P07LogUp = N3.frac (900030957167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900030957167 : Int) * 1099511627776 = (900030957167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P07LogArgument / pow2z q11EdgeS001G039082P07LogK)) = q11EdgeS001G039082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P07LogY_exact : logCoordinate q11EdgeS001G039082P07LogDown = q11EdgeS001G039082P07LogY := by
  have hBridge1 : q11EdgeS001G039082P07LogDown = N3.frac (450015478583) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450015478583 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99740335305 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P07LogDown - (1 : Rat)) = N3.frac (-99740335305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450015478583 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999771292471 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P07LogDown + (1 : Rat)) = N3.frac (999771292471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99740335305 : Int) * 549755813888 * (999771292471 : Int) = (-99740335305 : Int) * 549755813888 * (999771292471 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P07LogDown - (1 : Rat)) / (q11EdgeS001G039082P07LogDown + (1 : Rat))) = N3.frac (-99740335305) (999771292471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P07LogDown = ((q11EdgeS001G039082P07LogDown - (1 : Rat)) / (q11EdgeS001G039082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P07LogDown = N3.frac (-99740335305) (999771292471) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt23 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99740335305 : Int) * 999771292471 = (-99740335305 : Int) * 999771292471 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P07LogDown = q11EdgeS001G039082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P07LogH0 : Rat := ((11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636 : Rat) / 10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211)
def q11EdgeS001G039082P07LogH1 : Rat := ((11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211 : Rat) / 32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713)
def q11EdgeS001G039082P07LogH2 : Rat := ((11063615797209992129873459787558052861096728480362762346159943765936170656 : Rat) / 54924569655658320726361126434402695816513186735498731741592981770394307655)
def q11EdgeS001G039082P07LogH3 : Rat := ((1582243709775362100565909978728995401545545456113 : Rat) / 10989940320468488746949341635853112983524897850091)
def q11EdgeS001G039082P07LogH4 : Rat := ((11084502220121256499131476 : Rat) / 98954721087664248307298259)
def q11EdgeS001G039082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P07LogP1 : Rat := ((9948134486753829443025 : Rat) / 999542637249133821285841)
def q11EdgeS001G039082P07LogP2 : Rat := ((98965379766540877554006608149471381721150625 : Rat) / 999085483678953522449940148713919362138627077281)
def q11EdgeS001G039082P07LogP3 : Rat := ((984520907450214950031885580261076420948734005793985891505880640625 : Rat) / 998628539193787649570202298807321742118421577009067849847145123098078321)
def q11EdgeS001G039082P07LogP4 : Rat := ((9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625 : Rat) / 998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961)
def q11EdgeS001G039082P07LogP5 : Rat := ((97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625 : Rat) / 997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201)
def q11EdgeS001G039082P07LogP6 : Rat := ((969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625 : Rat) / 997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041)
theorem q11EdgeS001G039082P07LogH6_exact : hsum (q11EdgeS001G039082P07LogY ^ 2) 6 0 = q11EdgeS001G039082P07LogH6 := by
  have hBridge1 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt2 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge6 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge8 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P07LogH5_exact : hsum (q11EdgeS001G039082P07LogY ^ 2) 5 1 = q11EdgeS001G039082P07LogH5 := by
  have hBridge1 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt2 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge6 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge8 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9948134486753829443025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 999542637249133821285841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH6)) = q11EdgeS001G039082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 5 0 q11EdgeS001G039082P07LogH6 q11EdgeS001G039082P07LogH5 q11EdgeS001G039082P07LogH6_exact hBridge32
theorem q11EdgeS001G039082P07LogH4_exact : hsum (q11EdgeS001G039082P07LogY ^ 2) 4 2 = q11EdgeS001G039082P07LogH4 := by
  have hBridge1 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt2 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge6 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge8 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogH4 = N3.frac (11084502220121256499131476) (98954721087664248307298259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10994969009740472034144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9948134486753829443025 : Int) * (1 : Int) * (10994969009740472034144251 : Int) = (9948134486753829443025 : Int) * 999542637249133821285841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH5) = N3.frac (9948134486753829443025) (10994969009740472034144251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10994969009740472034144251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98954721087664248307298259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10994969009740472034144251 + (9948134486753829443025 : Int) * 9) * (98954721087664248307298259 : Int) = (11084502220121256499131476 : Int) * 9 * 10994969009740472034144251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH5)) = N3.frac (11084502220121256499131476) (98954721087664248307298259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98954721087664248307298259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98954721087664248307298259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11084502220121256499131476 : Int) * 98954721087664248307298259 = (11084502220121256499131476 : Int) * 98954721087664248307298259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH5)) = q11EdgeS001G039082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 4 1 q11EdgeS001G039082P07LogH5 q11EdgeS001G039082P07LogH4 q11EdgeS001G039082P07LogH5_exact hBridge32
theorem q11EdgeS001G039082P07LogH3_exact : hsum (q11EdgeS001G039082P07LogY ^ 2) 3 3 = q11EdgeS001G039082P07LogH3 := by
  have hBridge1 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt2 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge6 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge8 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogH3 = N3.frac (1582243709775362100565909978728995401545545456113) (10989940320468488746949341635853112983524897850091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P07LogH4 = N3.frac (11084502220121256499131476) (98954721087664248307298259) := rfl
  have hInt19 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98954721087664248307298259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10989940320468488746949341635853112983524897850091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9948134486753829443025 : Int) * (11084502220121256499131476 : Int) * (10989940320468488746949341635853112983524897850091 : Int) = (12252235422720851001718316464264975327702906100 : Int) * 999542637249133821285841 * 98954721087664248307298259 := rfl
  have hBridge23 : ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH4) = N3.frac (12252235422720851001718316464264975327702906100) (10989940320468488746949341635853112983524897850091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10989940320468488746949341635853112983524897850091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10989940320468488746949341635853112983524897850091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10989940320468488746949341635853112983524897850091 + (12252235422720851001718316464264975327702906100 : Int) * 7) * (10989940320468488746949341635853112983524897850091 : Int) = (1582243709775362100565909978728995401545545456113 : Int) * 7 * 10989940320468488746949341635853112983524897850091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH4)) = N3.frac (1582243709775362100565909978728995401545545456113) (10989940320468488746949341635853112983524897850091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10989940320468488746949341635853112983524897850091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10989940320468488746949341635853112983524897850091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1582243709775362100565909978728995401545545456113 : Int) * 10989940320468488746949341635853112983524897850091 = (1582243709775362100565909978728995401545545456113 : Int) * 10989940320468488746949341635853112983524897850091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH4)) = q11EdgeS001G039082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 3 2 q11EdgeS001G039082P07LogH4 q11EdgeS001G039082P07LogH3 q11EdgeS001G039082P07LogH4_exact hBridge32
theorem q11EdgeS001G039082P07LogH2_exact : hsum (q11EdgeS001G039082P07LogY ^ 2) 2 4 = q11EdgeS001G039082P07LogH2 := by
  have hBridge1 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt2 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge6 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge8 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogH2 = N3.frac (11063615797209992129873459787558052861096728480362762346159943765936170656) (54924569655658320726361126434402695816513186735498731741592981770394307655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P07LogH3 = N3.frac (1582243709775362100565909978728995401545545456113) (10989940320468488746949341635853112983524897850091) := rfl
  have hInt19 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10989940320468488746949341635853112983524897850091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10984913931131664145272225286880539163302637347099746348318596354078861531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9948134486753829443025 : Int) * (1582243709775362100565909978728995401545545456113 : Int) * (10984913931131664145272225286880539163302637347099746348318596354078861531 : Int) = (15740373215665596920246900135502739558818226652603199568269482371461825 : Int) * 999542637249133821285841 * 10989940320468488746949341635853112983524897850091 := rfl
  have hBridge23 : ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH3) = N3.frac (15740373215665596920246900135502739558818226652603199568269482371461825) (10984913931131664145272225286880539163302637347099746348318596354078861531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10984913931131664145272225286880539163302637347099746348318596354078861531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54924569655658320726361126434402695816513186735498731741592981770394307655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10984913931131664145272225286880539163302637347099746348318596354078861531 + (15740373215665596920246900135502739558818226652603199568269482371461825 : Int) * 5) * (54924569655658320726361126434402695816513186735498731741592981770394307655 : Int) = (11063615797209992129873459787558052861096728480362762346159943765936170656 : Int) * 5 * 10984913931131664145272225286880539163302637347099746348318596354078861531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH3)) = N3.frac (11063615797209992129873459787558052861096728480362762346159943765936170656) (54924569655658320726361126434402695816513186735498731741592981770394307655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54924569655658320726361126434402695816513186735498731741592981770394307655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54924569655658320726361126434402695816513186735498731741592981770394307655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11063615797209992129873459787558052861096728480362762346159943765936170656 : Int) * 54924569655658320726361126434402695816513186735498731741592981770394307655 = (11063615797209992129873459787558052861096728480362762346159943765936170656 : Int) * 54924569655658320726361126434402695816513186735498731741592981770394307655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH3)) = q11EdgeS001G039082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 2 3 q11EdgeS001G039082P07LogH3 q11EdgeS001G039082P07LogH2 q11EdgeS001G039082P07LogH3_exact hBridge32
theorem q11EdgeS001G039082P07LogH1_exact : hsum (q11EdgeS001G039082P07LogY ^ 2) 1 5 = q11EdgeS001G039082P07LogH1 := by
  have hBridge1 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt2 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge6 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge8 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogH1 = N3.frac (11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211) (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P07LogH2 = N3.frac (11063615797209992129873459787558052861096728480362762346159943765936170656) (54924569655658320726361126434402695816513186735498731741592981770394307655) := rfl
  have hInt19 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54924569655658320726361126434402695816513186735498731741592981770394307655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10979889840678093558122652271695630201111419803495713983667342553714318391651668855994195809882571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9948134486753829443025 : Int) * (11063615797209992129873459787558052861096728480362762346159943765936170656 : Int) * (10979889840678093558122652271695630201111419803495713983667342553714318391651668855994195809882571 : Int) = (22012467572083836925047231168993528609974390838081844881411504407817304806875165461862765774880 : Int) * 999542637249133821285841 * 54924569655658320726361126434402695816513186735498731741592981770394307655 := rfl
  have hBridge23 : ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH2) = N3.frac (22012467572083836925047231168993528609974390838081844881411504407817304806875165461862765774880) (10979889840678093558122652271695630201111419803495713983667342553714318391651668855994195809882571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10979889840678093558122652271695630201111419803495713983667342553714318391651668855994195809882571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10979889840678093558122652271695630201111419803495713983667342553714318391651668855994195809882571 + (22012467572083836925047231168993528609974390838081844881411504407817304806875165461862765774880 : Int) * 3) * (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 : Int) = (11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211 : Int) * 3 * 10979889840678093558122652271695630201111419803495713983667342553714318391651668855994195809882571 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH2)) = N3.frac (11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211) (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211 : Int) * 32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 = (11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211 : Int) * 32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH2)) = q11EdgeS001G039082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 1 4 q11EdgeS001G039082P07LogH2 q11EdgeS001G039082P07LogH1 q11EdgeS001G039082P07LogH2_exact hBridge32
theorem q11EdgeS001G039082P07LogH0_exact : hsum (q11EdgeS001G039082P07LogY ^ 2) 0 6 = q11EdgeS001G039082P07LogH0 := by
  have hBridge1 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt2 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge6 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge8 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P07LogH0 = N3.frac (11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636) (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P07LogH1 = N3.frac (11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211) (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713) := rfl
  have hInt19 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9948134486753829443025 : Int) * (11045927243394345068897793965202610786941342976009959518311577066937770306072294352379784107207211 : Int) * (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) = (36628789916061648352956274302758885207415554279864799494176810677730658875521209729404742624393694211261434918797884425 : Int) * 999542637249133821285841 * 32939669522034280674367956815086890603334259410487141951002027661142955174955006567982587429647713 := rfl
  have hBridge23 : ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH1) = N3.frac (36628789916061648352956274302758885207415554279864799494176810677730658875521209729404742624393694211261434918797884425) (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 + (36628789916061648352956274302758885207415554279864799494176810677730658875521209729404742624393694211261434918797884425 : Int) * 1) * (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) = (11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636 : Int) * 1 * 10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH1)) = N3.frac (11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636) (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636 : Int) * 10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 = (11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636 : Int) * 10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P07LogY ^ 2) * q11EdgeS001G039082P07LogH1)) = q11EdgeS001G039082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 0 5 q11EdgeS001G039082P07LogH1 q11EdgeS001G039082P07LogH0 q11EdgeS001G039082P07LogH1_exact hBridge32
theorem q11EdgeS001G039082P07LogP0_exact : (q11EdgeS001G039082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P07LogP0 := by
  have hBridge1 : q11EdgeS001G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P07LogP1_exact : (q11EdgeS001G039082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P07LogP1 := by
  have hBridge1 : q11EdgeS001G039082P07LogP1 = N3.frac (9948134486753829443025) (999542637249133821285841) := rfl
  have hBridge2 : q11EdgeS001G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt4 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge8 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge10 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9948134486753829443025 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 1 * 999542637249133821285841 := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogP0 * (q11EdgeS001G039082P07LogY ^ 2)) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9948134486753829443025 : Int) * 999542637249133821285841 = (9948134486753829443025 : Int) * 999542637249133821285841 := rfl
  have hBridge19 : (q11EdgeS001G039082P07LogP0 * (q11EdgeS001G039082P07LogY ^ 2)) = q11EdgeS001G039082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 0 q11EdgeS001G039082P07LogP0 q11EdgeS001G039082P07LogP1 q11EdgeS001G039082P07LogP0_exact hBridge19
theorem q11EdgeS001G039082P07LogP2_exact : (q11EdgeS001G039082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P07LogP2 := by
  have hBridge1 : q11EdgeS001G039082P07LogP2 = N3.frac (98965379766540877554006608149471381721150625) (999085483678953522449940148713919362138627077281) := rfl
  have hBridge2 : q11EdgeS001G039082P07LogP1 = N3.frac (9948134486753829443025) (999542637249133821285841) := rfl
  have hBridge3 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt4 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge8 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge10 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge9.trans hBridge8
  have hInt11 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999085483678953522449940148713919362138627077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9948134486753829443025 : Int) * (9948134486753829443025 : Int) * (999085483678953522449940148713919362138627077281 : Int) = (98965379766540877554006608149471381721150625 : Int) * 999542637249133821285841 * 999542637249133821285841 := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogP1 * (q11EdgeS001G039082P07LogY ^ 2)) = N3.frac (98965379766540877554006608149471381721150625) (999085483678953522449940148713919362138627077281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999085483678953522449940148713919362138627077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999085483678953522449940148713919362138627077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98965379766540877554006608149471381721150625 : Int) * 999085483678953522449940148713919362138627077281 = (98965379766540877554006608149471381721150625 : Int) * 999085483678953522449940148713919362138627077281 := rfl
  have hBridge19 : (q11EdgeS001G039082P07LogP1 * (q11EdgeS001G039082P07LogY ^ 2)) = q11EdgeS001G039082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 1 q11EdgeS001G039082P07LogP1 q11EdgeS001G039082P07LogP2 q11EdgeS001G039082P07LogP1_exact hBridge19
theorem q11EdgeS001G039082P07LogP3_exact : (q11EdgeS001G039082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P07LogP3 := by
  have hBridge1 : q11EdgeS001G039082P07LogP3 = N3.frac (984520907450214950031885580261076420948734005793985891505880640625) (998628539193787649570202298807321742118421577009067849847145123098078321) := rfl
  have hBridge2 : q11EdgeS001G039082P07LogP2 = N3.frac (98965379766540877554006608149471381721150625) (999085483678953522449940148713919362138627077281) := rfl
  have hBridge3 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt4 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge8 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge10 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge9.trans hBridge8
  have hInt11 : (999085483678953522449940148713919362138627077281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998628539193787649570202298807321742118421577009067849847145123098078321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98965379766540877554006608149471381721150625 : Int) * (9948134486753829443025 : Int) * (998628539193787649570202298807321742118421577009067849847145123098078321 : Int) = (984520907450214950031885580261076420948734005793985891505880640625 : Int) * 999085483678953522449940148713919362138627077281 * 999542637249133821285841 := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogP2 * (q11EdgeS001G039082P07LogY ^ 2)) = N3.frac (984520907450214950031885580261076420948734005793985891505880640625) (998628539193787649570202298807321742118421577009067849847145123098078321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998628539193787649570202298807321742118421577009067849847145123098078321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998628539193787649570202298807321742118421577009067849847145123098078321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (984520907450214950031885580261076420948734005793985891505880640625 : Int) * 998628539193787649570202298807321742118421577009067849847145123098078321 = (984520907450214950031885580261076420948734005793985891505880640625 : Int) * 998628539193787649570202298807321742118421577009067849847145123098078321 := rfl
  have hBridge19 : (q11EdgeS001G039082P07LogP2 * (q11EdgeS001G039082P07LogY ^ 2)) = q11EdgeS001G039082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 2 q11EdgeS001G039082P07LogP2 q11EdgeS001G039082P07LogP3 q11EdgeS001G039082P07LogP2_exact hBridge19
theorem q11EdgeS001G039082P07LogP4_exact : (q11EdgeS001G039082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P07LogP4 := by
  have hBridge1 : q11EdgeS001G039082P07LogP4 = N3.frac (9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625) (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961) := rfl
  have hBridge2 : q11EdgeS001G039082P07LogP3 = N3.frac (984520907450214950031885580261076420948734005793985891505880640625) (998628539193787649570202298807321742118421577009067849847145123098078321) := rfl
  have hBridge3 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt4 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge8 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge10 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge9.trans hBridge8
  have hInt11 : (998628539193787649570202298807321742118421577009067849847145123098078321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (984520907450214950031885580261076420948734005793985891505880640625 : Int) * (9948134486753829443025 : Int) * (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 : Int) = (9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625 : Int) * 998628539193787649570202298807321742118421577009067849847145123098078321 * 999542637249133821285841 := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogP3 * (q11EdgeS001G039082P07LogY ^ 2)) = N3.frac (9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625) (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625 : Int) * 998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 = (9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625 : Int) * 998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 := rfl
  have hBridge19 : (q11EdgeS001G039082P07LogP3 * (q11EdgeS001G039082P07LogY ^ 2)) = q11EdgeS001G039082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 3 q11EdgeS001G039082P07LogP3 q11EdgeS001G039082P07LogP4 q11EdgeS001G039082P07LogP3_exact hBridge19
theorem q11EdgeS001G039082P07LogP5_exact : (q11EdgeS001G039082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P07LogP5 := by
  have hBridge1 : q11EdgeS001G039082P07LogP5 = N3.frac (97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625) (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201) := rfl
  have hBridge2 : q11EdgeS001G039082P07LogP4 = N3.frac (9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625) (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961) := rfl
  have hBridge3 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt4 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge8 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge10 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge9.trans hBridge8
  have hInt11 : (998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9794146392335658519834630849300399739680289773570819456353663180289921175584473937890625 : Int) * (9948134486753829443025 : Int) * (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 : Int) = (97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625 : Int) * 998171803698008505283877479245057291010129073045064907606122050337665308331969895999472346352961 * 999542637249133821285841 := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogP4 * (q11EdgeS001G039082P07LogY ^ 2)) = N3.frac (97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625) (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625 : Int) * 997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 = (97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625 : Int) * 997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 := rfl
  have hBridge19 : (q11EdgeS001G039082P07LogP4 * (q11EdgeS001G039082P07LogY ^ 2)) = q11EdgeS001G039082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 4 q11EdgeS001G039082P07LogP4 q11EdgeS001G039082P07LogP5 q11EdgeS001G039082P07LogP4_exact hBridge19
theorem q11EdgeS001G039082P07LogP6_exact : (q11EdgeS001G039082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P07LogP6 := by
  have hBridge1 : q11EdgeS001G039082P07LogP6 = N3.frac (969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625) (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041) := rfl
  have hBridge2 : q11EdgeS001G039082P07LogP5 = N3.frac (97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625) (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201) := rfl
  have hBridge3 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hInt4 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge8 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge10 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge9.trans hBridge8
  have hInt11 : (997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97433485493909966528526308759858311312133516357606048228613142692446515537669967825509945876031468287119140625 : Int) * (9948134486753829443025 : Int) * (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 : Int) = (969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625 : Int) * 997715277096032128774940544742230869131358948199978624375316021531556270361573692726383725728455737371290763547857725201 * 999542637249133821285841 := rfl
  have hBridge15 : (q11EdgeS001G039082P07LogP5 * (q11EdgeS001G039082P07LogY ^ 2)) = N3.frac (969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625) (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625 : Int) * 997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 = (969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625 : Int) * 997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 := rfl
  have hBridge19 : (q11EdgeS001G039082P07LogP5 * (q11EdgeS001G039082P07LogY ^ 2)) = q11EdgeS001G039082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07LogY ^ 2) 5 q11EdgeS001G039082P07LogP5 q11EdgeS001G039082P07LogP6 q11EdgeS001G039082P07LogP5_exact hBridge19
def q11EdgeS001G039082P07LogPositive : QI := ⟨((542009704653 : Rat) / 1099511627776), ((33875606541 : Rat) / 68719476736)⟩
theorem q11EdgeS001G039082P07LogPositive_exact : logPos q11EdgeS001G039082P07LogArgument q11EdgeS001G039082P07LogK = q11EdgeS001G039082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P07LogArgument q11EdgeS001G039082P07LogK q11EdgeS001G039082P07LogDown q11EdgeS001G039082P07LogUp q11EdgeS001G039082P07LogY q11EdgeS001G039082P07LogH0 q11EdgeS001G039082P07LogP6 q11EdgeS001G039082P07LogPositive
    q11EdgeS001G039082P07LogDown_exact q11EdgeS001G039082P07LogUp_exact q11EdgeS001G039082P07LogY_exact q11EdgeS001G039082P07LogH0_exact q11EdgeS001G039082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P07LogDown = N3.frac (450015478583) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G039082P07LogUp = N3.frac (900030957167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082P07LogY = N3.frac (-99740335305) (999771292471) := rfl
  have hBridge7 : q11EdgeS001G039082P07LogH0 = N3.frac (11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636) (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211) := rfl
  have hBridge8 : q11EdgeS001G039082P07LogP6 = N3.frac (969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625) (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450015478583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450015478582 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999771292471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999771292470 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99740335305 : Int) * 1 < (0 : Int) * 999771292471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99740335304 rfl
  have hBridge16 : q11EdgeS001G039082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082P07LogY) = N3.frac (99740335305) (999771292471) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99740335305) (999771292471))
  have hInt18 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99740335305 : Int) * (11011496837972415064877302266467298445652363984479629667622653047524849632852831829719625725637406805295459833945232861636 : Int) * (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 : Int) = (-1098290386829315934911495456741284804786872103277904078990909117173808602700447590415012134014178889610858013431857146625879310858980 : Int) * 999771292471 * 10974868048056353416524345992164539560444948430199764868128476236847118973977310619990220983013013111084198399026434977211 := rfl
  have hBridge22 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0) = N3.frac (-1098290386829315934911495456741284804786872103277904078990909117173808602700447590415012134014178889610858013431857146625879310858980) (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1098290386829315934911495456741284804786872103277904078990909117173808602700447590415012134014178889610858013431857146625879310858980 : Int) * (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 : Int) = (-2196580773658631869822990913482569609573744206555808157981818234347617205400895180830024268028357779221716026863714293251758621717960 : Int) * 1 * 10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) = N3.frac (-2196580773658631869822990913482569609573744206555808157981818234347617205400895180830024268028357779221716026863714293251758621717960) (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (997030878659965418069090812358687385084590574430312860058781014487754233528861656695505209104485055889986575225328770593831444920864368926179728808525300311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99740335305 : Int) * (969281417206594711103396842029925739344462513607888502345534510830112806154871244693829683357515963374631969878498066309160400390625 : Int) * (997030878659965418069090812358687385084590574430312860058781014487754233528861656695505209104485055889986575225328770593831444920864368926179728808525300311 : Int) = (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625 : Int) * 999771292471 * 997258959292318275770623852310737834874971639217863457102714373791376841687831904919846790206931864675427854716998866398861329623976323050179041 := rfl
  have hBridge32 : ((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) = N3.frac (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625) (997030878659965418069090812358687385084590574430312860058781014487754233528861656695505209104485055889986575225328770593831444920864368926179728808525300311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999771292471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99740335305 : Int) * (-99740335305 : Int) * (999542637249133821285841 : Int) = (9948134486753829443025 : Int) * 999771292471 * 999771292471 := rfl
  have hBridge37 : (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) = N3.frac (9948134486753829443025) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082P07LogY ^ 2) = (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogY) := pow_two q11EdgeS001G039082P07LogY
  have hBridge39 : (q11EdgeS001G039082P07LogY ^ 2) = N3.frac (9948134486753829443025) (999542637249133821285841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 999542637249133821285841 - (9948134486753829443025 : Int) * 1) * (999542637249133821285841 : Int) = (989594502762379991842816 : Int) * 1 * 999542637249133821285841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2)) = N3.frac (989594502762379991842816) (999542637249133821285841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (997030878659965418069090812358687385084590574430312860058781014487754233528861656695505209104485055889986575225328770593831444920864368926179728808525300311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (999542637249133821285841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (987107742918950014092179495393440308072263750236145222746092493533159912855755778751383610608317928567965792954571402021736473922872989358407866787389505536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (989594502762379991842816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625 : Int) * 999542637249133821285841 * (987107742918950014092179495393440308072263750236145222746092493533159912855755778751383610608317928567965792954571402021736473922872989358407866787389505536 : Int) = (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625 : Int) * 997030878659965418069090812358687385084590574430312860058781014487754233528861656695505209104485055889986575225328770593831444920864368926179728808525300311 * (989594502762379991842816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))) = N3.frac (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625) (987107742918950014092179495393440308072263750236145222746092493533159912855755778751383610608317928567965792954571402021736473922872989358407866787389505536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (987107742918950014092179495393440308072263750236145222746092493533159912855755778751383610608317928567965792954571402021736473922872989358407866787389505536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625 : Int) * (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) = (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625 : Int) * 1 * 987107742918950014092179495393440308072263750236145222746092493533159912855755778751383610608317928567965792954571402021736473922872989358407866787389505536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2)))) = N3.frac (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625) (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G039082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G039082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G039082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900030957167 : Int) * 549755813888 - (450015478583 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G039082P07LogUp - q11EdgeS001G039082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900030957166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450015478583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (900030957166 : Int) = (1 : Int) * 1099511627776 * (450015478583 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082P07LogUp - q11EdgeS001G039082P07LogDown) / q11EdgeS001G039082P07LogDown) = N3.frac (1) (900030957166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2196580773658631869822990913482569609573744206555808157981818234347617205400895180830024268028357779221716026863714293251758621717960 : Int) * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 - (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625 : Int) * 10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381) * (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) = (-98805648113102028977319170648313011529235858260241472149201285849344030409648144139385441966965564598428947172198703597379386325252848654705486438669614505 : Int) * 10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) = N3.frac (-98805648113102028977319170648313011529235858260241472149201285849344030409648144139385441966965564598428947172198703597379386325252848654705486438669614505) (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-98805648113102028977319170648313011529235858260241472149201285849344030409648144139385441966965564598428947172198703597379386325252848654705486438669614505 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768) * (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 : Int) = (116014397784938207485910437675180929872544288069622273287805185265754966016970366355231168861334757159329953070742067784183837242593284133176116251001574419170504310382403 : Int) * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) + ((q11EdgeS001G039082P07LogK : Rat) * L2.lo)) = N3.frac (116014397784938207485910437675180929872544288069622273287805185265754966016970366355231168861334757159329953070742067784183837242593284133176116251001574419170504310382403) (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44868533769043182458735431608792741276011988647097510124822386069689086947988899034153800482196269480362081497935063728260748814676044970836721217608613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2196580773658631869822990913482569609573744206555808157981818234347617205400895180830024268028357779221716026863714293251758621717960 : Int) * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 + (96676453557091352942692407548542910086466722002253924516997891079644605176861325704865274682640620378875892006654057243469782127988990478515625 : Int) * 10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381) * (44868533769043182458735431608792741276011988647097510124822386069689086947988899034153800482196269480362081497935063728260748814676044970836721217608613888 : Int) = (-8982331646628061460927726176584329701285342949097139882290616181846366784317168629911974483232348549914878721040086528487825291887809917313591677973871205 : Int) * 10972358013103981394681702001224330555240656319903761450929105562192454450646003253976257561567824253880717729499647885261682900878381 * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) = N3.frac (-8982331646628061460927726176584329701285342949097139882290616181846366784317168629911974483232348549914878721040086528487825291887809917313591677973871205) (44868533769043182458735431608792741276011988647097510124822386069689086947988899034153800482196269480362081497935063728260748814676044970836721217608613888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44868533769043182458735431608792741276011988647097510124822386069689086947988899034153800482196269480362081497935063728260748814676044970836721217608613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900030957166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8982331646628061460927726176584329701285342949097139882290616181846366784317168629911974483232348549914878721040086528487825291887809917313591677973871205 : Int) * 900030957166 + (1 : Int) * 44868533769043182458735431608792741276011988647097510124822386069689086947988899034153800482196269480362081497935063728260748814676044970836721217608613888) * (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) = (-98805648112360301742044579045990676856103848783989968345300779521192931881840583965558331911350014608337481068531357239016017269841231406537420532552696407 : Int) * 44868533769043182458735431608792741276011988647097510124822386069689086947988899034153800482196269480362081497935063728260748814676044970836721217608613888 * 900030957166 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) + ((q11EdgeS001G039082P07LogUp - q11EdgeS001G039082P07LogDown) / q11EdgeS001G039082P07LogDown)) = N3.frac (-98805648112360301742044579045990676856103848783989968345300779521192931881840583965558331911350014608337481068531357239016017269841231406537420532552696407) (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-98805648112360301742044579045990676856103848783989968345300779521192931881840583965558331911350014608337481068531357239016017269841231406537420532552696407 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768) * (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 : Int) = (116014397785291890593175979454595016061899231928697926343919686362131943527031919557189677358593624365649360490410029535476710602220484712427851052808193392272694296322237 : Int) * 493553871459475007046089747696720154036131875118072611373046246766579956427877889375691805304158964283982896477285701010868236961436494679203933393694752768 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) + ((q11EdgeS001G039082P07LogUp - q11EdgeS001G039082P07LogDown) / q11EdgeS001G039082P07LogDown)) + ((q11EdgeS001G039082P07LogK : Rat) * L2.hi)) = N3.frac (116014397785291890593175979454595016061899231928697926343919686362131943527031919557189677358593624365649360490410029535476710602220484712427851052808193392272694296322237) (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542009704653 : Int) * 235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 ≤ (116014397784938207485910437675180929872544288069622273287805185265754966016970366355231168861334757159329953070742067784183837242593284133176116251001574419170504310382403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210595966556235427511104581674627964217116237203512721167497886853856971789825439779684776300282634090945176136528613812768884677116545843215606644610933995380259556425728 rfl
  have hInt115 : (116014397784938207485910437675180929872544288069622273287805185265754966016970366355231168861334757159329953070742067784183837242593284133176116251001574419170504310382403 : Int) * 1099511627776 < ((542009704653 : Int)+1) * 235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24748858930651077160988689436250099955691396729589224410622462442035722887469238610671194704279249970860022760492537258239910565877998509889906638973066004619740443574271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) + ((q11EdgeS001G039082P07LogK : Rat) * L2.lo))) = N3.frac (542009704653) 1099511627776 := root129_rdn_cert (542009704653 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542009704656 : Int)-1) * 235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 < (116014397785291890593175979454595016061899231928697926343919686362131943527031919557189677358593624365649360490410029535476710602220484712427851052808193392272694296322237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128785004568871872325035473054087121796867411795993000326844386480793361475460632033197550361236151746187360942621171822680443610252481143268952764037405826493694095654911 rfl
  have hInt119 : (116014397785291890593175979454595016061899231928697926343919686362131943527031919557189677358593624365649360490410029535476710602220484712427851052808193392272694296322237 : Int) * 1099511627776 ≤ (542009704656 : Int) * 235344825486886504672093271110878064172807633933101945578120349295892694677294678390355971004561884061805198897021151071008795242994544353105513283584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106559820918014632347057798056790942375940222137108945251275962815099333201834046357158420643325732315617837954399979248328351632742063209836560519546594173506305904345088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) + ((q11EdgeS001G039082P07LogUp - q11EdgeS001G039082P07LogDown) / q11EdgeS001G039082P07LogDown)) + ((q11EdgeS001G039082P07LogK : Rat) * L2.hi))) = N3.frac (542009704656) 1099511627776 := root129_rup_cert (542009704656 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082P07LogPositive.lo = N3.frac (542009704653) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082P07LogPositive.hi = N3.frac (33875606541) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542009704653 : Int) * 1099511627776 = (542009704653 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) + ((q11EdgeS001G039082P07LogK : Rat) * L2.lo))) = q11EdgeS001G039082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542009704656 : Int) * 68719476736 = (33875606541 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082P07LogY * q11EdgeS001G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P07LogY) * q11EdgeS001G039082P07LogP6) / ((1 : Rat) - (q11EdgeS001G039082P07LogY ^ 2))))) + ((q11EdgeS001G039082P07LogUp - q11EdgeS001G039082P07LogDown) / q11EdgeS001G039082P07LogDown)) + ((q11EdgeS001G039082P07LogK : Rat) * L2.hi))) = q11EdgeS001G039082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082P07LogValue : QI := ⟨((542009704653 : Rat) / 1099511627776), ((33875606541 : Rat) / 68719476736)⟩
theorem q11EdgeS001G039082P07LogValue_exact : logI q11EdgeS001G039082P07LogArgument = q11EdgeS001G039082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P07LogArgument q11EdgeS001G039082P07LogK q11EdgeS001G039082P07LogPositive q11EdgeS001G039082P07LogValue q11EdgeS001G039082P07LogK_exact q11EdgeS001G039082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P07LogArgument = N3.frac (644286606690567736631889658964977019285689) (393542360979856433717447197045195594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393542360979856433717447197045195594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393542360979856433717447197045195594140624 rfl
  have hInt7 : (0 : Int) * 393542360979856433717447197045195594140625 < (644286606690567736631889658964977019285689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644286606690567736631889658964977019285688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P07LogPositive.lo = N3.frac (542009704653) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082P07LogPositive.hi = N3.frac (33875606541) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G039082P07LogValue.lo = N3.frac (542009704653) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082P07LogValue.hi = N3.frac (33875606541) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (542009704653 : Int) * 1099511627776 = (542009704653 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082P07LogPositive.lo = q11EdgeS001G039082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33875606541 : Int) * 68719476736 = (33875606541 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G039082P07LogPositive.hi = q11EdgeS001G039082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P07AtanMagnitude : Rat := ((797904361217754891883 : Rat) / 87379843443750000000)
def q11EdgeS001G039082P07AtanReduced : Rat := ((87379843443750000000 : Rat) / 797904361217754891883)
def q11EdgeS001G039082P07AtanRatio : Rat := ((87379843443750000000 : Rat) / 797904361217754891883)
def q11EdgeS001G039082P07AtanDown : Rat := ((120409360531 : Rat) / 1099511627776)
def q11EdgeS001G039082P07AtanUp : Rat := ((30102340133 : Rat) / 274877906944)
def q11EdgeS001G039082P07AtanIndex : Nat := 0
theorem q11EdgeS001G039082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P07AtanArgument = q11EdgeS001G039082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P07AtanArgument = N3.frac (797904361217754891883) (87379843443750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87379843443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87379843443749999999 rfl
  have hInt5 : (0 : Int) * 87379843443750000000 ≤ (797904361217754891883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797904361217754891883 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P07AtanMagnitude = N3.frac (797904361217754891883) (87379843443750000000) := rfl
  have hInt8 : (87379843443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87379843443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (797904361217754891883 : Int) * 87379843443750000000 = (797904361217754891883 : Int) * 87379843443750000000 := rfl
  have hBridge11 : q11EdgeS001G039082P07AtanArgument = q11EdgeS001G039082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P07AtanMagnitude = q11EdgeS001G039082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P07AtanMagnitude = N3.frac (797904361217754891883) (87379843443750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87379843443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87379843443749999999 rfl
  have hInt5 : (1 : Int) * 87379843443750000000 < (797904361217754891883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710524517774004891882 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87379843443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87379843443750000000 * (797904361217754891883 : Int) = (87379843443750000000 : Int) * 1 * (797904361217754891883 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P07AtanMagnitude) = N3.frac (87379843443750000000) (797904361217754891883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P07AtanReduced = N3.frac (87379843443750000000) (797904361217754891883) := rfl
  have hInt14 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87379843443750000000 : Int) * 797904361217754891883 = (87379843443750000000 : Int) * 797904361217754891883 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P07AtanMagnitude) = q11EdgeS001G039082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P07AtanIndex_exact : atIdx q11EdgeS001G039082P07AtanReduced = q11EdgeS001G039082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P07AtanReduced = N3.frac (87379843443750000000) (797904361217754891883) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (797904361217754891883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797904361217754891882 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (87379843443750000000 : Int) * 8 < (1 : Int) * 797904361217754891883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98865613667754891882 rfl
  have hBridge13 : q11EdgeS001G039082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P07AtanIndex]
theorem q11EdgeS001G039082P07AtanRatio_exact : (q11EdgeS001G039082P07AtanReduced - (q11EdgeS001G039082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P07AtanReduced * ((q11EdgeS001G039082P07AtanIndex : Rat) / 4)) = q11EdgeS001G039082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P07AtanReduced = N3.frac (87379843443750000000) (797904361217754891883) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87379843443750000000 : Int) * 1 - (0 : Int) * 797904361217754891883) * (797904361217754891883 : Int) = (87379843443750000000 : Int) * 797904361217754891883 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P07AtanReduced - ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (87379843443750000000) (797904361217754891883) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87379843443750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 797904361217754891883 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P07AtanReduced * ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P07AtanReduced * ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (87379843443750000000 : Int) * 1 * (797904361217754891883 : Int) = (87379843443750000000 : Int) * 797904361217754891883 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P07AtanReduced - ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P07AtanReduced * ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (87379843443750000000) (797904361217754891883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P07AtanRatio = N3.frac (87379843443750000000) (797904361217754891883) := rfl
  have hInt35 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (797904361217754891883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (87379843443750000000 : Int) * 797904361217754891883 = (87379843443750000000 : Int) * 797904361217754891883 := rfl
  have hBridge38 : ((q11EdgeS001G039082P07AtanReduced - ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P07AtanReduced * ((q11EdgeS001G039082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P07AtanDown_exact : rdn q11EdgeS001G039082P07AtanRatio = q11EdgeS001G039082P07AtanDown := by
  have hBridge1 : q11EdgeS001G039082P07AtanRatio = N3.frac (87379843443750000000) (797904361217754891883) := rfl
  have hInt2 : 0 < (797904361217754891883 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120409360531 : Int) * 797904361217754891883 ≤ (87379843443750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 523701018470927530127 rfl
  have hInt4 : (87379843443750000000 : Int) * 1099511627776 < ((120409360531 : Int)+1) * 797904361217754891883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274203342746827361755 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P07AtanRatio) = N3.frac (120409360531) 1099511627776 := root129_rdn_cert (120409360531 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120409360531 : Int) * 1099511627776 = (120409360531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P07AtanRatio) = q11EdgeS001G039082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P07AtanUp_exact : rup q11EdgeS001G039082P07AtanRatio = q11EdgeS001G039082P07AtanUp := by
  have hBridge1 : q11EdgeS001G039082P07AtanRatio = N3.frac (87379843443750000000) (797904361217754891883) := rfl
  have hInt2 : 0 < (797904361217754891883 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120409360532 : Int)-1) * 797904361217754891883 < (87379843443750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523701018470927530126 rfl
  have hInt4 : (87379843443750000000 : Int) * 1099511627776 ≤ (120409360532 : Int) * 797904361217754891883 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274203342746827361756 rfl
  have hBridge5 : (rup q11EdgeS001G039082P07AtanRatio) = N3.frac (120409360532) 1099511627776 := root129_rup_cert (120409360532 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P07AtanUp = N3.frac (30102340133) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120409360532 : Int) * 274877906944 = (30102340133 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P07AtanRatio) = q11EdgeS001G039082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P07AtanH0 : Rat := ((8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G039082P07AtanH1 : Rat := ((2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G039082P07AtanH2 : Rat := ((1214033111800799254496270441599029232687814340779320599093941957146223924893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G039082P07AtanH3 : Rat := ((143352286897691036936885291633448279940624935964975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G039082P07AtanH4 : Rat := ((13167698288829561856350287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G039082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P07AtanP1 : Rat := ((14498414103484340601961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G039082P07AtanP2 : Rat := ((210204011516113635837488329530673943837045521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G039082P07AtanP3 : Rat := ((3047624805174206687049178467598243918316849666091435196732898866681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G039082P07AtanP4 : Rat := ((44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G039082P07AtanP5 : Rat := ((640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G039082P07AtanP6 : Rat := ((9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G039082P07AtanH6_exact : hsum (-q11EdgeS001G039082P07AtanDown ^ 2) 6 0 = q11EdgeS001G039082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge8 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (-14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P07AtanH5_exact : hsum (-q11EdgeS001G039082P07AtanDown ^ 2) 5 1 = q11EdgeS001G039082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge8 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (-14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14498414103484340601961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH6)) = q11EdgeS001G039082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P07AtanDown ^ 2) 5 0 q11EdgeS001G039082P07AtanH6 q11EdgeS001G039082P07AtanH5 q11EdgeS001G039082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8cc02399d934ef01 : q11EdgeS001G039082P07AtanH4 = N3.frac (13167698288829561856350287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanH4_exact : hsum (-q11EdgeS001G039082P07AtanDown ^ 2) 4 2 = q11EdgeS001G039082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge8 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (-14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P07AtanH4 = N3.frac (13167698288829561856350287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cc02399d934ef01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14498414103484340601961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14498414103484340601961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH5) = N3.frac (-14498414103484340601961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14498414103484340601961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13167698288829561856350287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH5)) = N3.frac (13167698288829561856350287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13167698288829561856350287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13167698288829561856350287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH5)) = q11EdgeS001G039082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P07AtanDown ^ 2) 4 1 q11EdgeS001G039082P07AtanH5 q11EdgeS001G039082P07AtanH4 q11EdgeS001G039082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b502716f8853d01b : q11EdgeS001G039082P07AtanH3 = N3.frac (143352286897691036936885291633448279940624935964975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanH3_exact : hsum (-q11EdgeS001G039082P07AtanDown ^ 2) 3 3 = q11EdgeS001G039082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge8 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (-14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P07AtanH3 = N3.frac (143352286897691036936885291633448279940624935964975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b502716f8853d01b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P07AtanH4 = N3.frac (13167698288829561856350287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8cc02399d934ef01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14498414103484340601961 : Int) * (13167698288829561856350287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-190910742581193137897072400780534143616055112807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH4) = N3.frac (-190910742581193137897072400780534143616055112807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-190910742581193137897072400780534143616055112807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143352286897691036936885291633448279940624935964975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH4)) = N3.frac (143352286897691036936885291633448279940624935964975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143352286897691036936885291633448279940624935964975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143352286897691036936885291633448279940624935964975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH4)) = q11EdgeS001G039082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P07AtanDown ^ 2) 3 2 q11EdgeS001G039082P07AtanH4 q11EdgeS001G039082P07AtanH3 q11EdgeS001G039082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_417925b1d7ced41c : q11EdgeS001G039082P07AtanH2 = N3.frac (1214033111800799254496270441599029232687814340779320599093941957146223924893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanH2_exact : hsum (-q11EdgeS001G039082P07AtanDown ^ 2) 2 4 = q11EdgeS001G039082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge8 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (-14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P07AtanH2 = N3.frac (1214033111800799254496270441599029232687814340779320599093941957146223924893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_417925b1d7ced41c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P07AtanH3 = N3.frac (143352286897691036936885291633448279940624935964975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b502716f8853d01b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14498414103484340601961 : Int) * (143352286897691036936885291633448279940624935964975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2078380818124217180990945283162659756126399951096667776866228069912315975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH3) = N3.frac (-2078380818124217180990945283162659756126399951096667776866228069912315975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2078380818124217180990945283162659756126399951096667776866228069912315975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214033111800799254496270441599029232687814340779320599093941957146223924893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH3)) = N3.frac (1214033111800799254496270441599029232687814340779320599093941957146223924893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214033111800799254496270441599029232687814340779320599093941957146223924893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214033111800799254496270441599029232687814340779320599093941957146223924893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH3)) = q11EdgeS001G039082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P07AtanDown ^ 2) 2 3 q11EdgeS001G039082P07AtanH3 q11EdgeS001G039082P07AtanH2 q11EdgeS001G039082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d0f545378cb9980 : q11EdgeS001G039082P07AtanH1 = N3.frac (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanH1_exact : hsum (-q11EdgeS001G039082P07AtanDown ^ 2) 1 5 = q11EdgeS001G039082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge8 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (-14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P07AtanH1 = N3.frac (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d0f545378cb9980
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P07AtanH2 = N3.frac (1214033111800799254496270441599029232687814340779320599093941957146223924893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_417925b1d7ced41c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14498414103484340601961 : Int) * (1214033111800799254496270441599029232687814340779320599093941957146223924893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17601554790229689166230798655025046959823801148553801720464481622178001584577280527459775672515173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH2) = N3.frac (-17601554790229689166230798655025046959823801148553801720464481622178001584577280527459775672515173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17601554790229689166230798655025046959823801148553801720464481622178001584577280527459775672515173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH2)) = N3.frac (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH2)) = q11EdgeS001G039082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P07AtanDown ^ 2) 1 4 q11EdgeS001G039082P07AtanH2 q11EdgeS001G039082P07AtanH1 q11EdgeS001G039082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_112f2c1b2d09ee6e : q11EdgeS001G039082P07AtanH0 = N3.frac (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanH0_exact : hsum (-q11EdgeS001G039082P07AtanDown ^ 2) 0 6 = q11EdgeS001G039082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge8 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (-14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P07AtanH0 = N3.frac (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_112f2c1b2d09ee6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P07AtanH1 = N3.frac (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d0f545378cb9980
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14498414103484340601961 : Int) * (2449463471698421456000019271970807645406299922173380147568368575412485781692062554749061434739230107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35513335744042109612872367716065877579872863906481765483412618502545753545789178334312089142339495845292368048086074439827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH1) = N3.frac (-35513335744042109612872367716065877579872863906481765483412618502545753545789178334312089142339495845292368048086074439827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35513335744042109612872367716065877579872863906481765483412618502545753545789178334312089142339495845292368048086074439827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH1)) = N3.frac (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P07AtanDown ^ 2)) * q11EdgeS001G039082P07AtanH1)) = q11EdgeS001G039082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P07AtanDown ^ 2) 0 5 q11EdgeS001G039082P07AtanH1 q11EdgeS001G039082P07AtanH0 q11EdgeS001G039082P07AtanH1_exact hBridge33
theorem q11EdgeS001G039082P07AtanP0_exact : (q11EdgeS001G039082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_684efc99b07a3a6c : q11EdgeS001G039082P07AtanP1 = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanP1_exact : (q11EdgeS001G039082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P07AtanP1 = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_684efc99b07a3a6c
  have hBridge2 : q11EdgeS001G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge10 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14498414103484340601961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07AtanP0 * (q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14498414103484340601961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14498414103484340601961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P07AtanP0 * (q11EdgeS001G039082P07AtanDown ^ 2)) = q11EdgeS001G039082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07AtanDown ^ 2) 0 q11EdgeS001G039082P07AtanP0 q11EdgeS001G039082P07AtanP1 q11EdgeS001G039082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_afe3f570def5e5e6 : q11EdgeS001G039082P07AtanP2 = N3.frac (210204011516113635837488329530673943837045521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanP2_exact : (q11EdgeS001G039082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P07AtanP2 = N3.frac (210204011516113635837488329530673943837045521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afe3f570def5e5e6
  have hBridge2 : q11EdgeS001G039082P07AtanP1 = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_684efc99b07a3a6c
  have hBridge3 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge10 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14498414103484340601961 : Int) * (14498414103484340601961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (210204011516113635837488329530673943837045521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07AtanP1 * (q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (210204011516113635837488329530673943837045521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210204011516113635837488329530673943837045521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (210204011516113635837488329530673943837045521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P07AtanP1 * (q11EdgeS001G039082P07AtanDown ^ 2)) = q11EdgeS001G039082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07AtanDown ^ 2) 1 q11EdgeS001G039082P07AtanP1 q11EdgeS001G039082P07AtanP2 q11EdgeS001G039082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a7a6294afd4f243 : q11EdgeS001G039082P07AtanP3 = N3.frac (3047624805174206687049178467598243918316849666091435196732898866681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanP3_exact : (q11EdgeS001G039082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P07AtanP3 = N3.frac (3047624805174206687049178467598243918316849666091435196732898866681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a7a6294afd4f243
  have hBridge2 : q11EdgeS001G039082P07AtanP2 = N3.frac (210204011516113635837488329530673943837045521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afe3f570def5e5e6
  have hBridge3 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge10 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210204011516113635837488329530673943837045521 : Int) * (14498414103484340601961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3047624805174206687049178467598243918316849666091435196732898866681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07AtanP2 * (q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (3047624805174206687049178467598243918316849666091435196732898866681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3047624805174206687049178467598243918316849666091435196732898866681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3047624805174206687049178467598243918316849666091435196732898866681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P07AtanP2 * (q11EdgeS001G039082P07AtanDown ^ 2)) = q11EdgeS001G039082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07AtanDown ^ 2) 2 q11EdgeS001G039082P07AtanP2 q11EdgeS001G039082P07AtanP3 q11EdgeS001G039082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_efccf10712dad141 : q11EdgeS001G039082P07AtanP4 = N3.frac (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanP4_exact : (q11EdgeS001G039082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P07AtanP4 = N3.frac (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efccf10712dad141
  have hBridge2 : q11EdgeS001G039082P07AtanP3 = N3.frac (3047624805174206687049178467598243918316849666091435196732898866681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a7a6294afd4f243
  have hBridge3 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge10 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3047624805174206687049178467598243918316849666091435196732898866681 : Int) * (14498414103484340601961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07AtanP3 * (q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P07AtanP3 * (q11EdgeS001G039082P07AtanDown ^ 2)) = q11EdgeS001G039082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07AtanDown ^ 2) 3 q11EdgeS001G039082P07AtanP3 q11EdgeS001G039082P07AtanP4 q11EdgeS001G039082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f5952c2fcc183aa2 : q11EdgeS001G039082P07AtanP5 = N3.frac (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanP5_exact : (q11EdgeS001G039082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P07AtanP5 = N3.frac (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5952c2fcc183aa2
  have hBridge2 : q11EdgeS001G039082P07AtanP4 = N3.frac (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efccf10712dad141
  have hBridge3 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge10 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44185726457466434036040067163466338805166046214694995225026708026012561899763810226161441 : Int) * (14498414103484340601961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07AtanP4 * (q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P07AtanP4 * (q11EdgeS001G039082P07AtanDown ^ 2)) = q11EdgeS001G039082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07AtanDown ^ 2) 4 q11EdgeS001G039082P07AtanP4 q11EdgeS001G039082P07AtanP5 q11EdgeS001G039082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f3fc4eb30b7b7b4 : q11EdgeS001G039082P07AtanP6 = N3.frac (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanP6_exact : (q11EdgeS001G039082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P07AtanP6 = N3.frac (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f3fc4eb30b7b7b4
  have hBridge2 : q11EdgeS001G039082P07AtanP5 = N3.frac (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5952c2fcc183aa2
  have hBridge3 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120409360531 : Int) * (120409360531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14498414103484340601961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P07AtanDown ^ 2) = (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanDown) := pow_two q11EdgeS001G039082P07AtanDown
  have hBridge10 : (q11EdgeS001G039082P07AtanDown ^ 2) = N3.frac (14498414103484340601961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (640622959643632518227735896759835317797263730020138580934228601627307274720317212829074033337864422884307185801 : Int) * (14498414103484340601961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P07AtanP5 * (q11EdgeS001G039082P07AtanDown ^ 2)) = N3.frac (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P07AtanP5 * (q11EdgeS001G039082P07AtanDown ^ 2)) = q11EdgeS001G039082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P07AtanDown ^ 2) 5 q11EdgeS001G039082P07AtanP5 q11EdgeS001G039082P07AtanP6 q11EdgeS001G039082P07AtanP5_exact hBridge19
def q11EdgeS001G039082P07AtanSeries : QI := ⟨((16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Rat) / (45045 * 2 ^ 520)), ((16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G039082P07AtanShifted : QI := ⟨((16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Rat) / (45045 * 2 ^ 520)), ((16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G039082P07AtanPositive : QI := ⟨((4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G039082P07AtanValue : QI := ⟨((200897172519 : Rat) / 137438953472), ((803588690077 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a8f344bed7091951 : q11EdgeS001G039082P07AtanSeries.lo = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8d368e66ff5b764 : q11EdgeS001G039082P07AtanSeries.hi = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanSeries_exact : atser q11EdgeS001G039082P07AtanRatio = q11EdgeS001G039082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P07AtanRatio q11EdgeS001G039082P07AtanDown q11EdgeS001G039082P07AtanUp q11EdgeS001G039082P07AtanH0 q11EdgeS001G039082P07AtanP6 q11EdgeS001G039082P07AtanSeries
    q11EdgeS001G039082P07AtanDown_exact q11EdgeS001G039082P07AtanUp_exact q11EdgeS001G039082P07AtanH0_exact q11EdgeS001G039082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P07AtanDown = N3.frac (120409360531) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P07AtanUp = N3.frac (30102340133) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G039082P07AtanH0 = N3.frac (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_112f2c1b2d09ee6e
  have hBridge7 : q11EdgeS001G039082P07AtanP6 = N3.frac (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f3fc4eb30b7b7b4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (120409360531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120409360531 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (120409360531 : Int) * (8911982491827096153544887563274370266972557708246777706474822051910798256742565561057409059973338090080112122837483990108013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1073086112904368581666989700298161724347885422975489368777940141522596504748121878295265861091075467336011175271642368485856174949034903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanH0) = N3.frac (1073086112904368581666989700298161724347885422975489368777940141522596504748121878295265861091075467336011175271642368485856174949034903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (120409360531 : Int) * (9288016953113121266326245075261244284632122145403516127387852980201645140380895728728252330155289181756890676675450957734294211955761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1118364181925437941383800113134594392079932378109521177857716912763122694787447380465158108947209058302729437481366926846837874670207756871469091 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanP6) = N3.frac (1118364181925437941383800113134594392079932378109521177857716912763122694787447380465158108947209058302729437481366926846837874670207756871469091) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1118364181925437941383800113134594392079932378109521177857716912763122694787447380465158108947209058302729437481366926846837874670207756871469091 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1118364181925437941383800113134594392079932378109521177857716912763122694787447380465158108947209058302729437481366926846837874670207756871469091 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanP6) / (13 : Rat)) = N3.frac (1118364181925437941383800113134594392079932378109521177857716912763122694787447380465158108947209058302729437481366926846837874670207756871469091) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1073086112904368581666989700298161724347885422975489368777940141522596504748121878295265861091075467336011175271642368485856174949034903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1118364181925437941383800113134594392079932378109521177857716912763122694787447380465158108947209058302729437481366926846837874670207756871469091 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanH0) - ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanP6) / (13 : Rat))) = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1073086112904368581666989700298161724347885422975489368777940141522596504748121878295265861091075467336011175271642368485856174949034903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1118364181925437941383800113134594392079932378109521177857716912763122694787447380465158108947209058302729437481366926846837874670207756871469091 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16864659611283748878915528451237205586958819074500465772974839444910405461912706658296754756207251628985411370515737227194997426784030762125625712352866957992379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanH0) + ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanP6) / (13 : Rat))) = N3.frac (16864659611283748878915528451237205586958819074500465772974839444910405461912706658296754756207251628985411370515737227194997426784030762125625712352866957992379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30102340133 : Int) * 1099511627776 - (120409360531 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G039082P07AtanUp - q11EdgeS001G039082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16864659611283748878915528451237205586958819074500465772974839444910405461912706658296754756207251628985411370515737227194997426784030762125625712352866957992379 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanH0) + ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P07AtanUp - q11EdgeS001G039082P07AtanDown)) = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P07AtanSeries.lo = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8f344bed7091951
  have hBridge52 : q11EdgeS001G039082P07AtanSeries.hi = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d368e66ff5b764
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanH0) - ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanP6) / (13 : Rat))) = q11EdgeS001G039082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanH0) + ((q11EdgeS001G039082P07AtanDown * q11EdgeS001G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P07AtanUp - q11EdgeS001G039082P07AtanDown)) = q11EdgeS001G039082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c8fd4b14c49f5ffc : q11EdgeS001G039082P07AtanShifted.lo = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6e86653c9a0c7b0 : q11EdgeS001G039082P07AtanShifted.hi = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanShifted_exact : atanS q11EdgeS001G039082P07AtanReduced = q11EdgeS001G039082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P07AtanReduced q11EdgeS001G039082P07AtanRatio q11EdgeS001G039082P07AtanIndex q11EdgeS001G039082P07AtanSeries q11EdgeS001G039082P07AtanShifted
    q11EdgeS001G039082P07AtanIndex_exact q11EdgeS001G039082P07AtanRatio_exact q11EdgeS001G039082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P07AtanSeries.lo = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8f344bed7091951
  have hBridge5 : q11EdgeS001G039082P07AtanSeries.hi = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d368e66ff5b764
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P07AtanSeries.lo) = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P07AtanSeries.hi) = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P07AtanShifted.lo = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8fd4b14c49f5ffc
  have hBridge17 : q11EdgeS001G039082P07AtanShifted.hi = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6e86653c9a0c7b0
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P07AtanSeries.lo) = q11EdgeS001G039082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P07AtanSeries.hi) = q11EdgeS001G039082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1928fd291e04c3be : q11EdgeS001G039082P07AtanPositive.lo = N3.frac (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_763aa8a5b02c9586 : q11EdgeS001G039082P07AtanPositive.hi = N3.frac (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P07AtanPositive_exact : atanP q11EdgeS001G039082P07AtanMagnitude = q11EdgeS001G039082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P07AtanMagnitude q11EdgeS001G039082P07AtanReduced q11EdgeS001G039082P07AtanShifted q11EdgeS001G039082P07AtanPositive
    q11EdgeS001G039082P07AtanReduced_exact q11EdgeS001G039082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P07AtanMagnitude = N3.frac (797904361217754891883) (87379843443750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87379843443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87379843443749999999 rfl
  have hInt7 : (1 : Int) * 87379843443750000000 < (797904361217754891883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710524517774004891882 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P07AtanShifted.lo = N3.frac (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8fd4b14c49f5ffc
  have hBridge24 : q11EdgeS001G039082P07AtanShifted.hi = N3.frac (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6e86653c9a0c7b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16864659611424368042364512321299789634174852250742911376311183070400856187159031528271891098565570817397906366356631631307361188112356216190099253164488798970299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P07AtanShifted.hi) = N3.frac (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16864659611275998615134785166303415852174796335363351841594540463147851483707258218021877745860628083290407211741699312193251553980982175654161172597747677191749 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P07AtanShifted.lo) = N3.frac (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P07AtanPositive.lo = N3.frac (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1928fd291e04c3be
  have hBridge46 : q11EdgeS001G039082P07AtanPositive.hi = N3.frac (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_763aa8a5b02c9586
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P07AtanShifted.hi) = q11EdgeS001G039082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P07AtanShifted.lo) = q11EdgeS001G039082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P07AtanValue_exact : atanI q11EdgeS001G039082P07AtanArgument = q11EdgeS001G039082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P07AtanArgument q11EdgeS001G039082P07AtanMagnitude q11EdgeS001G039082P07AtanPositive q11EdgeS001G039082P07AtanValue
    q11EdgeS001G039082P07AtanMagnitude_exact q11EdgeS001G039082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P07AtanArgument = N3.frac (797904361217754891883) (87379843443750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87379843443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87379843443749999999 rfl
  have hInt7 : (0 : Int) * 87379843443750000000 ≤ (797904361217754891883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797904361217754891883 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P07AtanPositive.lo = N3.frac (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1928fd291e04c3be
  have hBridge10 : q11EdgeS001G039082P07AtanPositive.hi = N3.frac (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_763aa8a5b02c9586
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1607177380152 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1967117091555873423157027695409335019423679795862786944124300203562339289281778493233124552437408000013006919495668468396144078103795368960864749886624118720112748749737951232 rfl
  have hInt13 : (4310606741165114827081086029015085046569013923116148507067226588045688740987868226482111450263748168512859917232868507994377973750814136515539039514503338579782284391985843057 : Int) * 1099511627776 < ((1607177380152 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 981880507097760787537854902462649056808293023417410124721196989955467647899192813261213473738999055164226894234850399576059748318392781640878920618644719679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P07AtanPositive.lo) = N3.frac (1607177380152) 1099511627776 := root129_rdn_cert (1607177380152 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1607177380154 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2129651919651292588027560279323220139989651576706195181650122987619348144939185118965320862932796632269899627538537068361689467927836701283723107941963261625878453218101428223 rfl
  have hInt17 : (4310606741167944749337608954992750605737418601825485988153888821207431765506209430678040888558069443771442049613333450357859312537853839477682813174025570870620401853398905999 : Int) * 1099511627776 ≤ (1607177380154 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 819345679002341622667322318548763936242321242574001887195374205898458792241786187529017163243610422907334186191981799610514358494351449318020562563305576774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G039082P07AtanPositive.hi) = N3.frac (1607177380154) 1099511627776 := root129_rup_cert (1607177380154 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P07AtanValue.lo = N3.frac (200897172519) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G039082P07AtanValue.hi = N3.frac (803588690077) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607177380152 : Int) * 137438953472 = (200897172519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P07AtanPositive.lo) = q11EdgeS001G039082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607177380154 : Int) * 549755813888 = (803588690077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P07AtanPositive.hi) = q11EdgeS001G039082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P07 : EV := ⟨⟨((-829921472317 : Rat) / 1099511627776), ((-414960736157 : Rat) / 549755813888)⟩, ⟨((542009704653 : Rat) / 2199023255552), ((33875606541 : Rat) / 137438953472)⟩, ⟨((200897172519 : Rat) / 137438953472), ((803588690077 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G039082P07AtU_exact : edge q11EdgeS001G039082P07U q11EdgeS001G039082Y = q11EdgeS001G039082P07 := by
  refine q11Edge082_exact q11EdgeS001G039082P07U q11EdgeS001G039082Y q11EdgeS001G039082P07LogArgument q11EdgeS001G039082P07AtanArgument q11EdgeS001G039082P07LogValue q11EdgeS001G039082P07AtanValue q11EdgeS001G039082P07
    q11EdgeS001G039082P07LogArgument_exact q11EdgeS001G039082P07AtanArgument_exact q11EdgeS001G039082P07LogValue_exact q11EdgeS001G039082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P07U = N3.frac (797904361217754891883) (627329547351195975625) := rfl
  have hBridge5 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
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
  have hInt17 : 0 < (627329547351195975625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627329547351195975624 rfl
  have hInt18 : (0 : Int) * 627329547351195975625 ≤ (797904361217754891883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797904361217754891883 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P07LogValue.lo = N3.frac (542009704653) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082P07LogValue.hi = N3.frac (33875606541) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (542009704653 : Int) * (2199023255552 : Int) = (542009704653 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.lo) = N3.frac (542009704653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (33875606541 : Int) * (137438953472 : Int) = (33875606541 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.hi) = N3.frac (33875606541) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P07AtanValue.lo = N3.frac (200897172519) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G039082P07AtanValue.hi = N3.frac (803588690077) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((542009704653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657013550899 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657013550899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (797904361217754891883 : Int) * (-1657013550899 : Int) * (1379512263520189512599648337920000 : Int) = (-1322138338859230377163677662452817 : Int) * 627329547351195975625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1322138338859230377163677662452817) (1379512263520189512599648337920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077743955875148056718475264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (200897172519 : Int) * (1077743955875148056718475264 : Int) = (219429543537528185278828125 : Int) * 1003727275761913561 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.lo) = N3.frac (219429543537528185278828125) (1077743955875148056718475264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077743955875148056718475264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379512263520189512599648337920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1322138338859230377163677662452817 : Int) * 1077743955875148056718475264 + (219429543537528185278828125 : Int) * 1379512263520189512599648337920000) * (1379512263520189512599648337920000 : Int) = (-1041268523131194300006777662452817 : Int) * 1379512263520189512599648337920000 * 1077743955875148056718475264 := rfl
  have hBridge57 : ((q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.lo)) = N3.frac (-1041268523131194300006777662452817) (1379512263520189512599648337920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((33875606541 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103563346931 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.hi) - (1 : Rat)) = N3.frac (-103563346931) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627329547351195975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86219516470011844537478021120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (797904361217754891883 : Int) * (-103563346931 : Int) * (86219516470011844537478021120000 : Int) = (-82633646178552291505001524861073 : Int) * 627329547351195975625 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82633646178552291505001524861073) (86219516470011844537478021120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (803588690077 : Int) * (4310975823500592226873901056 : Int) = (877718174151204989158359375 : Int) * 1003727275761913561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.hi) = N3.frac (877718174151204989158359375) (4310975823500592226873901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86219516470011844537478021120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86219516470011844537478021120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82633646178552291505001524861073 : Int) * 4310975823500592226873901056 + (877718174151204989158359375 : Int) * 86219516470011844537478021120000) * (86219516470011844537478021120000 : Int) = (-65079282695528191721834337361073 : Int) * 86219516470011844537478021120000 * 4310975823500592226873901056 := rfl
  have hBridge77 : ((q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.hi)) = N3.frac (-65079282695528191721834337361073) (86219516470011844537478021120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379512263520189512599648337920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-829921472317 : Int) * 1379512263520189512599648337920000 ≤ (-1041268523131194300006777662452817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142016348177775306995244893995008 rfl
  have hInt80 : (-1041268523131194300006777662452817 : Int) * 1099511627776 < ((-829921472317 : Int)+1) * 1379512263520189512599648337920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1237495915342414205604403443924991 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.lo))) = N3.frac (-829921472317) 1099511627776 := root129_rdn_cert (-829921472317 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86219516470011844537478021120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-829921472314 : Int)-1) * 86219516470011844537478021120000 < (-65079282695528191721834337361073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24950487860769012379358804836351 rfl
  have hInt84 : (-65079282695528191721834337361073 : Int) * 1099511627776 ≤ (-829921472314 : Int) * 86219516470011844537478021120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61269028609242832158119216283648 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.hi))) = N3.frac (-829921472314) 1099511627776 := root129_rup_cert (-829921472314 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P07.g.lo = N3.frac (-829921472317) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-829921472317 : Int) * 1099511627776 = (-829921472317 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.lo))) = q11EdgeS001G039082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P07.g.hi = N3.frac (-414960736157) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-829921472314 : Int) * 549755813888 = (-414960736157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P07AtanValue.hi))) = q11EdgeS001G039082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P07.l.lo = N3.frac (542009704653) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (542009704653 : Int) * 2199023255552 = (542009704653 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.lo) = q11EdgeS001G039082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P07.l.hi = N3.frac (33875606541) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (33875606541 : Int) * 137438953472 = (33875606541 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P07LogValue.hi) = q11EdgeS001G039082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P07.a.lo = N3.frac (200897172519) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200897172519 : Int) * 137438953472 = (200897172519 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G039082P07AtanValue.lo = q11EdgeS001G039082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P07.a.hi = N3.frac (803588690077) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803588690077 : Int) * 549755813888 = (803588690077 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G039082P07AtanValue.hi = q11EdgeS001G039082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P07_exact : edge (q11EdgeS001G039082X - pinnedEdge 7) q11EdgeS001G039082Y = q11EdgeS001G039082P07 := by
  rw [q11EdgeS001G039082P07U_exact]
  exact q11EdgeS001G039082P07AtU_exact

end Li2Lean.P0.Q11Data
end
