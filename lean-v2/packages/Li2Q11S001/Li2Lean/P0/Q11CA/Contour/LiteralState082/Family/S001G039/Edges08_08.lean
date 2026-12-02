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
def q11EdgeS001G039082P08U : Rat := ((5755905342390843159439 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082P08LogArgument : Rat := ((33619101481139722053753454021556259574794721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082P08AtanArgument : Rat := ((5755905342390843159439 : Rat) / 699038747550000000000)
theorem q11EdgeS001G039082P08U_exact : q11EdgeS001G039082X - pinnedEdge 8 = q11EdgeS001G039082P08U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 32 - (40 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (5755905342390843159439 : Int) * 5018636378809567805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G039082X - pinnedEdge 8) = N3.frac (5755905342390843159439) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082P08U = N3.frac (5755905342390843159439) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5755905342390843159439 : Int) * 5018636378809567805000 = (5755905342390843159439 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X - pinnedEdge 8) = q11EdgeS001G039082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082P08LogArgument_exact : q11EdgeS001G039082P08U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082P08LogArgument := by
  have hBridge1 : q11EdgeS001G039082P08U = N3.frac (5755905342390843159439) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5755905342390843159439 : Int) * (5755905342390843159439 : Int) * (25186711102710811757916620610892518025000000 : Int) = (33130446310563449422750954021556259574794721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082P08U * q11EdgeS001G039082P08U) = N3.frac (33130446310563449422750954021556259574794721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08U ^ 2) = (q11EdgeS001G039082P08U * q11EdgeS001G039082P08U) := pow_two q11EdgeS001G039082P08U
  have hBridge8 : (q11EdgeS001G039082P08U ^ 2) = N3.frac (33130446310563449422750954021556259574794721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33130446310563449422750954021556259574794721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (33619101481139722053753454021556259574794721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082P08U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (33619101481139722053753454021556259574794721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082P08LogArgument = N3.frac (33619101481139722053753454021556259574794721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33619101481139722053753454021556259574794721 : Int) * 25186711102710811757916620610892518025000000 = (33619101481139722053753454021556259574794721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082P08U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082P08AtanArgument_exact : q11EdgeS001G039082P08U / q11EdgeS001G039082Y = q11EdgeS001G039082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G039082P08U = N3.frac (5755905342390843159439) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5755905342390843159439 : Int) * 1003727275761913561 * (699038747550000000000 : Int) = (5755905342390843159439 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082P08U / q11EdgeS001G039082Y) = N3.frac (5755905342390843159439) (699038747550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082P08AtanArgument = N3.frac (5755905342390843159439) (699038747550000000000) := rfl
  have hInt10 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5755905342390843159439 : Int) * 699038747550000000000 = (5755905342390843159439 : Int) * 699038747550000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082P08U / q11EdgeS001G039082Y) = q11EdgeS001G039082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082P08LogK : Int := 1
def q11EdgeS001G039082P08LogDown : Rat := ((733811430225 : Rat) / 1099511627776)
def q11EdgeS001G039082P08LogUp : Rat := ((366905715113 : Rat) / 549755813888)
def q11EdgeS001G039082P08LogY : Rat := ((-365700197551 : Rat) / 1833323058001)
theorem q11EdgeS001G039082P08LogK_exact : logRed q11EdgeS001G039082P08LogArgument = q11EdgeS001G039082P08LogK := by
  have hBridge1 : q11EdgeS001G039082P08LogArgument = N3.frac (33619101481139722053753454021556259574794721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1165475051464690925380542132748705924604319 : Int) * 33619101481139722053753454021556259574794721 + (1555670522806403831415265958852264732277343 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082P08LogArgument.num = (33619101481139722053753454021556259574794721 : Int) ∧ q11EdgeS001G039082P08LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (-1165475051464690925380542132748705924604319) (1555670522806403831415265958852264732277343) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33619101481139722053753454021556259574794721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33619101481139722053753454021556259574794721 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33619101481139722053753454021556259574794721 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33619101481139722053753454021556259574794721 : Int) * 1 * (25186711102710811757916620610892518025000000 : Int) = (33619101481139722053753454021556259574794721 : Int) * 25186711102710811757916620610892518025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G039082P08LogArgument / pow2z (0 : Int)) = N3.frac (33619101481139722053753454021556259574794721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt41 : (4 : Int) * 25186711102710811757916620610892518025000000 < (33619101481139722053753454021556259574794721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110460032575919129593879621098706624384162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G039082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33619101481139722053753454021556259574794721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G039082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G039082P08LogDown_exact : rdn (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK) = q11EdgeS001G039082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogArgument = N3.frac (33619101481139722053753454021556259574794721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50373422205421623515833241221785036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33619101481139722053753454021556259574794721 : Int) * 1 * (50373422205421623515833241221785036050000000 : Int) = (33619101481139722053753454021556259574794721 : Int) * 25186711102710811757916620610892518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK) = N3.frac (33619101481139722053753454021556259574794721) (50373422205421623515833241221785036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50373422205421623515833241221785036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733811430225 : Int) * 50373422205421623515833241221785036050000000 ≤ (33619101481139722053753454021556259574794721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6253057719582328268192626490844696511770496 rfl
  have hInt18 : (33619101481139722053753454021556259574794721 : Int) * 1099511627776 < ((733811430225 : Int)+1) * 50373422205421623515833241221785036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44120364485839295247640614730940339538229503 rfl
  have hBridge19 : (rdn (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK)) = N3.frac (733811430225) 1099511627776 := root129_rdn_cert (733811430225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P08LogDown = N3.frac (733811430225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733811430225 : Int) * 1099511627776 = (733811430225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK)) = q11EdgeS001G039082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P08LogUp_exact : rup (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK) = q11EdgeS001G039082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G039082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G039082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogArgument = N3.frac (33619101481139722053753454021556259574794721) (25186711102710811757916620610892518025000000) := rfl
  have hInt10 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50373422205421623515833241221785036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33619101481139722053753454021556259574794721 : Int) * 1 * (50373422205421623515833241221785036050000000 : Int) = (33619101481139722053753454021556259574794721 : Int) * 25186711102710811757916620610892518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK) = N3.frac (33619101481139722053753454021556259574794721) (50373422205421623515833241221785036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50373422205421623515833241221785036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733811430226 : Int)-1) * 50373422205421623515833241221785036050000000 < (33619101481139722053753454021556259574794721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6253057719582328268192626490844696511770495 rfl
  have hInt18 : (33619101481139722053753454021556259574794721 : Int) * 1099511627776 ≤ (733811430226 : Int) * 50373422205421623515833241221785036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44120364485839295247640614730940339538229504 rfl
  have hBridge19 : (rup (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK)) = N3.frac (733811430226) 1099511627776 := root129_rup_cert (733811430226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G039082P08LogUp = N3.frac (366905715113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733811430226 : Int) * 549755813888 = (366905715113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G039082P08LogArgument / pow2z q11EdgeS001G039082P08LogK)) = q11EdgeS001G039082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G039082P08LogY_exact : logCoordinate q11EdgeS001G039082P08LogDown = q11EdgeS001G039082P08LogY := by
  have hBridge1 : q11EdgeS001G039082P08LogDown = N3.frac (733811430225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733811430225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365700197551 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082P08LogDown - (1 : Rat)) = N3.frac (-365700197551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733811430225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833323058001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082P08LogDown + (1 : Rat)) = N3.frac (1833323058001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365700197551 : Int) * 1099511627776 * (1833323058001 : Int) = (-365700197551 : Int) * 1099511627776 * (1833323058001 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082P08LogDown - (1 : Rat)) / (q11EdgeS001G039082P08LogDown + (1 : Rat))) = N3.frac (-365700197551) (1833323058001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082P08LogDown = ((q11EdgeS001G039082P08LogDown - (1 : Rat)) / (q11EdgeS001G039082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082P08LogDown = N3.frac (-365700197551) (1833323058001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt23 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365700197551 : Int) * 1833323058001 = (-365700197551 : Int) * 1833323058001 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082P08LogDown = q11EdgeS001G039082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082P08LogH0 : Rat := ((1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108 : Rat) / 1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465)
def q11EdgeS001G039082P08LogH1 : Rat := ((151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843 : Rat) / 442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465)
def q11EdgeS001G039082P08LogH2 : Rat := ((27084553050690264677989179591343807522778235983953431654579207727476140161888 : Rat) / 131564052674588400294667560008631373828853470244058475855250315425530275823465)
def q11EdgeS001G039082P08LogH3 : Rat := ((1154122830624965685716443665713772436073443850693039 : Rat) / 7828692542366976580281810392768726293424367028776693)
def q11EdgeS001G039082P08LogH4 : Rat := ((38175437495379081948854420 : Rat) / 332746270064815663001484099)
def q11EdgeS001G039082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P08LogP1 : Rat := ((133736634488840426397601 : Rat) / 3361073434998138010116001)
def q11EdgeS001G039082P08LogP2 : Rat := ((17885487404401702618044769310656360594138555201 : Rat) / 11296814635450182655529307926073198114609476232001)
def q11EdgeS001G039082P08LogP3 : Rat := ((2391944891657229781102945369321523676080530477339517490071439312472801 : Rat) / 37969423571309783634824692643183657670664782177217453349278590310398348001)
def q11EdgeS001G039082P08LogP4 : Rat := ((319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401 : Rat) / 127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001)
def q11EdgeS001G039082P08LogP5 : Rat := ((42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001 : Rat) / 428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001)
def q11EdgeS001G039082P08LogP6 : Rat := ((5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601 : Rat) / 1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001)
theorem q11EdgeS001G039082P08LogH6_exact : hsum (q11EdgeS001G039082P08LogY ^ 2) 6 0 = q11EdgeS001G039082P08LogH6 := by
  have hBridge1 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt2 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge6 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge8 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082P08LogH5_exact : hsum (q11EdgeS001G039082P08LogY ^ 2) 5 1 = q11EdgeS001G039082P08LogH5 := by
  have hBridge1 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt2 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge6 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge8 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133736634488840426397601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3361073434998138010116001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH6)) = q11EdgeS001G039082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 5 0 q11EdgeS001G039082P08LogH6 q11EdgeS001G039082P08LogH5 q11EdgeS001G039082P08LogH6_exact hBridge32
theorem q11EdgeS001G039082P08LogH4_exact : hsum (q11EdgeS001G039082P08LogY ^ 2) 4 2 = q11EdgeS001G039082P08LogH4 := by
  have hBridge1 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt2 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge6 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge8 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogH4 = N3.frac (38175437495379081948854420) (332746270064815663001484099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36971807784979518111276011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133736634488840426397601 : Int) * (1 : Int) * (36971807784979518111276011 : Int) = (133736634488840426397601 : Int) * 3361073434998138010116001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH5) = N3.frac (133736634488840426397601) (36971807784979518111276011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36971807784979518111276011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332746270064815663001484099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36971807784979518111276011 + (133736634488840426397601 : Int) * 9) * (332746270064815663001484099 : Int) = (38175437495379081948854420 : Int) * 9 * 36971807784979518111276011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH5)) = N3.frac (38175437495379081948854420) (332746270064815663001484099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332746270064815663001484099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332746270064815663001484099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38175437495379081948854420 : Int) * 332746270064815663001484099 = (38175437495379081948854420 : Int) * 332746270064815663001484099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH5)) = q11EdgeS001G039082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 4 1 q11EdgeS001G039082P08LogH5 q11EdgeS001G039082P08LogH4 q11EdgeS001G039082P08LogH5_exact hBridge32
theorem q11EdgeS001G039082P08LogH3_exact : hsum (q11EdgeS001G039082P08LogY ^ 2) 3 3 = q11EdgeS001G039082P08LogH3 := by
  have hBridge1 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt2 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge6 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge8 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogH3 = N3.frac (1154122830624965685716443665713772436073443850693039) (7828692542366976580281810392768726293424367028776693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P08LogH4 = N3.frac (38175437495379081948854420) (332746270064815663001484099) := rfl
  have hInt19 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332746270064815663001484099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1118384648909568082897401484681246613346338146968099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133736634488840426397601 : Int) * (38175437495379081948854420 : Int) * (1118384648909568082897401484681246613346338146968099 : Int) = (5105454530771086117006025861789403246729386246420 : Int) * 3361073434998138010116001 * 332746270064815663001484099 := rfl
  have hBridge23 : ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH4) = N3.frac (5105454530771086117006025861789403246729386246420) (1118384648909568082897401484681246613346338146968099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1118384648909568082897401484681246613346338146968099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7828692542366976580281810392768726293424367028776693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1118384648909568082897401484681246613346338146968099 + (5105454530771086117006025861789403246729386246420 : Int) * 7) * (7828692542366976580281810392768726293424367028776693 : Int) = (1154122830624965685716443665713772436073443850693039 : Int) * 7 * 1118384648909568082897401484681246613346338146968099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH4)) = N3.frac (1154122830624965685716443665713772436073443850693039) (7828692542366976580281810392768726293424367028776693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7828692542366976580281810392768726293424367028776693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7828692542366976580281810392768726293424367028776693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1154122830624965685716443665713772436073443850693039 : Int) * 7828692542366976580281810392768726293424367028776693 = (1154122830624965685716443665713772436073443850693039 : Int) * 7828692542366976580281810392768726293424367028776693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH4)) = q11EdgeS001G039082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 3 2 q11EdgeS001G039082P08LogH4 q11EdgeS001G039082P08LogH3 q11EdgeS001G039082P08LogH4_exact hBridge32
theorem q11EdgeS001G039082P08LogH2_exact : hsum (q11EdgeS001G039082P08LogY ^ 2) 2 4 = q11EdgeS001G039082P08LogH2 := by
  have hBridge1 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt2 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge6 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge8 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogH2 = N3.frac (27084553050690264677989179591343807522778235983953431654579207727476140161888) (131564052674588400294667560008631373828853470244058475855250315425530275823465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P08LogH3 = N3.frac (1154122830624965685716443665713772436073443850693039) (7828692542366976580281810392768726293424367028776693) := rfl
  have hInt19 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7828692542366976580281810392768726293424367028776693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26312810534917680058933512001726274765770694048811695171050063085106055164693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133736634488840426397601 : Int) * (1154122830624965685716443665713772436073443850693039 : Int) * (26312810534917680058933512001726274765770694048811695171050063085106055164693 : Int) = (154348503154516923811133517923506551401508387028347296705828928474016999439 : Int) * 3361073434998138010116001 * 7828692542366976580281810392768726293424367028776693 := rfl
  have hBridge23 : ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH3) = N3.frac (154348503154516923811133517923506551401508387028347296705828928474016999439) (26312810534917680058933512001726274765770694048811695171050063085106055164693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26312810534917680058933512001726274765770694048811695171050063085106055164693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131564052674588400294667560008631373828853470244058475855250315425530275823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26312810534917680058933512001726274765770694048811695171050063085106055164693 + (154348503154516923811133517923506551401508387028347296705828928474016999439 : Int) * 5) * (131564052674588400294667560008631373828853470244058475855250315425530275823465 : Int) = (27084553050690264677989179591343807522778235983953431654579207727476140161888 : Int) * 5 * 26312810534917680058933512001726274765770694048811695171050063085106055164693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH3)) = N3.frac (27084553050690264677989179591343807522778235983953431654579207727476140161888) (131564052674588400294667560008631373828853470244058475855250315425530275823465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131564052674588400294667560008631373828853470244058475855250315425530275823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131564052674588400294667560008631373828853470244058475855250315425530275823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27084553050690264677989179591343807522778235983953431654579207727476140161888 : Int) * 131564052674588400294667560008631373828853470244058475855250315425530275823465 = (27084553050690264677989179591343807522778235983953431654579207727476140161888 : Int) * 131564052674588400294667560008631373828853470244058475855250315425530275823465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH3)) = q11EdgeS001G039082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 2 3 q11EdgeS001G039082P08LogH3 q11EdgeS001G039082P08LogH2 q11EdgeS001G039082P08LogH3_exact hBridge32
theorem q11EdgeS001G039082P08LogH1_exact : hsum (q11EdgeS001G039082P08LogY ^ 2) 1 5 = q11EdgeS001G039082P08LogH1 := by
  have hBridge1 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt2 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge6 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge8 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogH1 = N3.frac (151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843) (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P08LogH2 = N3.frac (27084553050690264677989179591343807522778235983953431654579207727476140161888) (131564052674588400294667560008631373828853470244058475855250315425530275823465) := rfl
  have hInt19 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131564052674588400294667560008631373828853470244058475855250315425530275823465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133736634488840426397601 : Int) * (27084553050690264677989179591343807522778235983953431654579207727476140161888 : Int) * (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) = (3622196971633771836691240723716299655896428185546416759020948027501701436097392038217279688794830688 : Int) * 3361073434998138010116001 * 131564052674588400294667560008631373828853470244058475855250315425530275823465 := rfl
  have hBridge23 : ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH2) = N3.frac (3622196971633771836691240723716299655896428185546416759020948027501701436097392038217279688794830688) (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 + (3622196971633771836691240723716299655896428185546416759020948027501701436097392038217279688794830688 : Int) * 3) * (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) = (151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843 : Int) * 3 * 442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH2)) = N3.frac (151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843) (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843 : Int) * 442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 = (151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843 : Int) * 442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH2)) = q11EdgeS001G039082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 1 4 q11EdgeS001G039082P08LogH2 q11EdgeS001G039082P08LogH1 q11EdgeS001G039082P08LogH2_exact hBridge32
theorem q11EdgeS001G039082P08LogH0_exact : hsum (q11EdgeS001G039082P08LogY ^ 2) 0 6 = q11EdgeS001G039082P08LogH0 := by
  have hBridge1 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt2 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge6 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge8 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082P08LogH0 = N3.frac (1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108) (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082P08LogH1 = N3.frac (151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843) (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465) := rfl
  have hInt19 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133736634488840426397601 : Int) * (151021011120052038788149678363756147074641393332770940394398227164982981629876281996107747665610751843 : Int) * (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) = (20197041764297505043287657898262797903880124864588987808411250249933482683191670332317545771414020814384218522706905661528643 : Int) * 3361073434998138010116001 * 442196442445254800854375312920119542256234895441673570906131837412443840581336669873671403930447763465 := rfl
  have hBridge23 : ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH1) = N3.frac (20197041764297505043287657898262797903880124864588987808411250249933482683191670332317545771414020814384218522706905661528643) (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 + (20197041764297505043287657898262797903880124864588987808411250249933482683191670332317545771414020814384218522706905661528643 : Int) * 1) * (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) = (1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108 : Int) * 1 * 1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH1)) = N3.frac (1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108) (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108 : Int) * 1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 = (1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108 : Int) * 1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082P08LogY ^ 2) * q11EdgeS001G039082P08LogH1)) = q11EdgeS001G039082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 0 5 q11EdgeS001G039082P08LogH1 q11EdgeS001G039082P08LogH0 q11EdgeS001G039082P08LogH1_exact hBridge32
theorem q11EdgeS001G039082P08LogP0_exact : (q11EdgeS001G039082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P08LogP0 := by
  have hBridge1 : q11EdgeS001G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082P08LogP1_exact : (q11EdgeS001G039082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P08LogP1 := by
  have hBridge1 : q11EdgeS001G039082P08LogP1 = N3.frac (133736634488840426397601) (3361073434998138010116001) := rfl
  have hBridge2 : q11EdgeS001G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt4 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge8 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge10 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133736634488840426397601 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1 * 3361073434998138010116001 := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogP0 * (q11EdgeS001G039082P08LogY ^ 2)) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133736634488840426397601 : Int) * 3361073434998138010116001 = (133736634488840426397601 : Int) * 3361073434998138010116001 := rfl
  have hBridge19 : (q11EdgeS001G039082P08LogP0 * (q11EdgeS001G039082P08LogY ^ 2)) = q11EdgeS001G039082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 0 q11EdgeS001G039082P08LogP0 q11EdgeS001G039082P08LogP1 q11EdgeS001G039082P08LogP0_exact hBridge19
theorem q11EdgeS001G039082P08LogP2_exact : (q11EdgeS001G039082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P08LogP2 := by
  have hBridge1 : q11EdgeS001G039082P08LogP2 = N3.frac (17885487404401702618044769310656360594138555201) (11296814635450182655529307926073198114609476232001) := rfl
  have hBridge2 : q11EdgeS001G039082P08LogP1 = N3.frac (133736634488840426397601) (3361073434998138010116001) := rfl
  have hBridge3 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt4 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge8 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge10 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge9.trans hBridge8
  have hInt11 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11296814635450182655529307926073198114609476232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133736634488840426397601 : Int) * (133736634488840426397601 : Int) * (11296814635450182655529307926073198114609476232001 : Int) = (17885487404401702618044769310656360594138555201 : Int) * 3361073434998138010116001 * 3361073434998138010116001 := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogP1 * (q11EdgeS001G039082P08LogY ^ 2)) = N3.frac (17885487404401702618044769310656360594138555201) (11296814635450182655529307926073198114609476232001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11296814635450182655529307926073198114609476232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11296814635450182655529307926073198114609476232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17885487404401702618044769310656360594138555201 : Int) * 11296814635450182655529307926073198114609476232001 = (17885487404401702618044769310656360594138555201 : Int) * 11296814635450182655529307926073198114609476232001 := rfl
  have hBridge19 : (q11EdgeS001G039082P08LogP1 * (q11EdgeS001G039082P08LogY ^ 2)) = q11EdgeS001G039082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 1 q11EdgeS001G039082P08LogP1 q11EdgeS001G039082P08LogP2 q11EdgeS001G039082P08LogP1_exact hBridge19
theorem q11EdgeS001G039082P08LogP3_exact : (q11EdgeS001G039082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P08LogP3 := by
  have hBridge1 : q11EdgeS001G039082P08LogP3 = N3.frac (2391944891657229781102945369321523676080530477339517490071439312472801) (37969423571309783634824692643183657670664782177217453349278590310398348001) := rfl
  have hBridge2 : q11EdgeS001G039082P08LogP2 = N3.frac (17885487404401702618044769310656360594138555201) (11296814635450182655529307926073198114609476232001) := rfl
  have hBridge3 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt4 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge8 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge10 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge9.trans hBridge8
  have hInt11 : (11296814635450182655529307926073198114609476232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37969423571309783634824692643183657670664782177217453349278590310398348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17885487404401702618044769310656360594138555201 : Int) * (133736634488840426397601 : Int) * (37969423571309783634824692643183657670664782177217453349278590310398348001 : Int) = (2391944891657229781102945369321523676080530477339517490071439312472801 : Int) * 11296814635450182655529307926073198114609476232001 * 3361073434998138010116001 := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogP2 * (q11EdgeS001G039082P08LogY ^ 2)) = N3.frac (2391944891657229781102945369321523676080530477339517490071439312472801) (37969423571309783634824692643183657670664782177217453349278590310398348001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37969423571309783634824692643183657670664782177217453349278590310398348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37969423571309783634824692643183657670664782177217453349278590310398348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2391944891657229781102945369321523676080530477339517490071439312472801 : Int) * 37969423571309783634824692643183657670664782177217453349278590310398348001 = (2391944891657229781102945369321523676080530477339517490071439312472801 : Int) * 37969423571309783634824692643183657670664782177217453349278590310398348001 := rfl
  have hBridge19 : (q11EdgeS001G039082P08LogP2 * (q11EdgeS001G039082P08LogY ^ 2)) = q11EdgeS001G039082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 2 q11EdgeS001G039082P08LogP2 q11EdgeS001G039082P08LogP3 q11EdgeS001G039082P08LogP2_exact hBridge19
theorem q11EdgeS001G039082P08LogP4_exact : (q11EdgeS001G039082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P08LogP4 := by
  have hBridge1 : q11EdgeS001G039082P08LogP4 = N3.frac (319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401) (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001) := rfl
  have hBridge2 : q11EdgeS001G039082P08LogP3 = N3.frac (2391944891657229781102945369321523676080530477339517490071439312472801) (37969423571309783634824692643183657670664782177217453349278590310398348001) := rfl
  have hBridge3 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt4 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge8 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge10 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge9.trans hBridge8
  have hInt11 : (37969423571309783634824692643183657670664782177217453349278590310398348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2391944891657229781102945369321523676080530477339517490071439312472801 : Int) * (133736634488840426397601 : Int) * (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 : Int) = (319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401 : Int) * 37969423571309783634824692643183657670664782177217453349278590310398348001 * 3361073434998138010116001 := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogP3 * (q11EdgeS001G039082P08LogY ^ 2)) = N3.frac (319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401) (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401 : Int) * 127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 = (319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401 : Int) * 127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 := rfl
  have hBridge19 : (q11EdgeS001G039082P08LogP3 * (q11EdgeS001G039082P08LogY ^ 2)) = q11EdgeS001G039082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 3 q11EdgeS001G039082P08LogP3 q11EdgeS001G039082P08LogP4 q11EdgeS001G039082P08LogP3_exact hBridge19
theorem q11EdgeS001G039082P08LogP5_exact : (q11EdgeS001G039082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P08LogP5 := by
  have hBridge1 : q11EdgeS001G039082P08LogP5 = N3.frac (42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001) (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001) := rfl
  have hBridge2 : q11EdgeS001G039082P08LogP4 = N3.frac (319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401) (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001) := rfl
  have hBridge3 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt4 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge8 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge10 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge9.trans hBridge8
  have hInt11 : (127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319890659693011953446548454221004222580489605545700008288210787987029279804079496331724150401 : Int) * (133736634488840426397601 : Int) * (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 : Int) = (42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001 : Int) * 127618020907721443248015963324709824604973995798462791026300674577905870297644060569602136776464001 * 3361073434998138010116001 := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogP4 * (q11EdgeS001G039082P08LogY ^ 2)) = N3.frac (42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001) (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001 : Int) * 428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 = (42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001 : Int) * 428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 := rfl
  have hBridge19 : (q11EdgeS001G039082P08LogP4 * (q11EdgeS001G039082P08LogY ^ 2)) = q11EdgeS001G039082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 4 q11EdgeS001G039082P08LogP4 q11EdgeS001G039082P08LogP5 q11EdgeS001G039082P08LogP4_exact hBridge19
theorem q11EdgeS001G039082P08LogP6_exact : (q11EdgeS001G039082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P08LogP6 := by
  have hBridge1 : q11EdgeS001G039082P08LogP6 = N3.frac (5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601) (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001) := rfl
  have hBridge2 : q11EdgeS001G039082P08LogP5 = N3.frac (42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001) (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001) := rfl
  have hBridge3 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hInt4 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge8 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge10 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge9.trans hBridge8
  have hInt11 : (428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42781100231758378460647927915924357121039788178440510247994614842261292913217744436150381495186773051502764749588001 : Int) * (133736634488840426397601 : Int) * (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 : Int) = (5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601 : Int) * 428933539899979505816820420579819692457949589459328349588020392400733679216751584666296859034666702182391444262984610580001 * 3361073434998138010116001 := rfl
  have hBridge15 : (q11EdgeS001G039082P08LogP5 * (q11EdgeS001G039082P08LogY ^ 2)) = N3.frac (5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601) (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601 : Int) * 1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 = (5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601 : Int) * 1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 := rfl
  have hBridge19 : (q11EdgeS001G039082P08LogP5 * (q11EdgeS001G039082P08LogY ^ 2)) = q11EdgeS001G039082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08LogY ^ 2) 5 q11EdgeS001G039082P08LogP5 q11EdgeS001G039082P08LogP6 q11EdgeS001G039082P08LogP5_exact hBridge19
def q11EdgeS001G039082P08LogPositive : QI := ⟨((317514639261 : Rat) / 1099511627776), ((317514642889 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P08LogPositive_exact : logPos q11EdgeS001G039082P08LogArgument q11EdgeS001G039082P08LogK = q11EdgeS001G039082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082P08LogArgument q11EdgeS001G039082P08LogK q11EdgeS001G039082P08LogDown q11EdgeS001G039082P08LogUp q11EdgeS001G039082P08LogY q11EdgeS001G039082P08LogH0 q11EdgeS001G039082P08LogP6 q11EdgeS001G039082P08LogPositive
    q11EdgeS001G039082P08LogDown_exact q11EdgeS001G039082P08LogUp_exact q11EdgeS001G039082P08LogY_exact q11EdgeS001G039082P08LogH0_exact q11EdgeS001G039082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P08LogDown = N3.frac (733811430225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082P08LogUp = N3.frac (366905715113) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082P08LogY = N3.frac (-365700197551) (1833323058001) := rfl
  have hBridge7 : q11EdgeS001G039082P08LogH0 = N3.frac (1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108) (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465) := rfl
  have hBridge8 : q11EdgeS001G039082P08LogP6 = N3.frac (5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601) (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733811430225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733811430224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833323058001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833323058000 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365700197551 : Int) * 1 < (0 : Int) * 1833323058001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365700197550 rfl
  have hBridge16 : q11EdgeS001G039082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082P08LogY) = N3.frac (365700197551) (1833323058001) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365700197551) (1833323058001))
  have hInt18 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365700197551 : Int) * (1506451757517726492698570415207338032270675452341161719130901909918475681169235911201036162326534143876370572893948581321232108 : Int) * (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 : Int) = (-550909705325283727764253559936607613026221626025369126135009604485989762908378863389942418238708440184735375428200041961610770486324167508 : Int) * 1833323058001 * 1486254715753428987655282757309075234366795327476572731322490659668542198486044240868718616555120123061986354371241675659703465 := rfl
  have hBridge22 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0) = N3.frac (-550909705325283727764253559936607613026221626025369126135009604485989762908378863389942418238708440184735375428200041961610770486324167508) (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-550909705325283727764253559936607613026221626025369126135009604485989762908378863389942418238708440184735375428200041961610770486324167508 : Int) * (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 : Int) = (-1101819410650567455528507119873215226052443252050738252270019208971979525816757726779884836477416880369470750856400083923221540972648335016 : Int) * 1 * 2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) = N3.frac (-1101819410650567455528507119873215226052443252050738252270019208971979525816757726779884836477416880369470750856400083923221540972648335016) (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2643059917907223691085751054511514371102370980690719349862111001799336526811241530304561761212827932227658206294249422166911352309735617331211586810631591754001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365700197551 : Int) * (5721400364725116715676428027570078872751623557182289141590468903953644743011635336869055483497336924957335320233439752945566500529364785601 : Int) * (2643059917907223691085751054511514371102370980690719349862111001799336526811241530304561761212827932227658206294249422166911352309735617331211586810631591754001 : Int) = (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151 : Int) * 1833323058001 * 1441677126337535004133141448498260926609625786839424415331425770669603993515349069651556420965047599268613550975684509508817658584331621749900696001 := rfl
  have hBridge32 : ((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) = N3.frac (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151) (2643059917907223691085751054511514371102370980690719349862111001799336526811241530304561761212827932227658206294249422166911352309735617331211586810631591754001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833323058001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365700197551 : Int) * (-365700197551 : Int) * (3361073434998138010116001 : Int) = (133736634488840426397601 : Int) * 1833323058001 * 1833323058001 := rfl
  have hBridge37 : (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) = N3.frac (133736634488840426397601) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082P08LogY ^ 2) = (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogY) := pow_two q11EdgeS001G039082P08LogY
  have hBridge39 : (q11EdgeS001G039082P08LogY ^ 2) = N3.frac (133736634488840426397601) (3361073434998138010116001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3361073434998138010116001 - (133736634488840426397601 : Int) * 1) * (3361073434998138010116001 : Int) = (3227336800509297583718400 : Int) * 1 * 3361073434998138010116001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2)) = N3.frac (3227336800509297583718400) (3361073434998138010116001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2643059917907223691085751054511514371102370980690719349862111001799336526811241530304561761212827932227658206294249422166911352309735617331211586810631591754001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3361073434998138010116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2537892939259088686012464626407114581062269881591998873983588884955439102830576986799104067771046185045465104528350235919393640925582606713749864644753122918400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3227336800509297583718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151 : Int) * 3361073434998138010116001 * (2537892939259088686012464626407114581062269881591998873983588884955439102830576986799104067771046185045465104528350235919393640925582606713749864644753122918400 : Int) = (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151 : Int) * 2643059917907223691085751054511514371102370980690719349862111001799336526811241530304561761212827932227658206294249422166911352309735617331211586810631591754001 * (3227336800509297583718400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))) = N3.frac (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151) (2537892939259088686012464626407114581062269881591998873983588884955439102830576986799104067771046185045465104528350235919393640925582606713749864644753122918400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2537892939259088686012464626407114581062269881591998873983588884955439102830576986799104067771046185045465104528350235919393640925582606713749864644753122918400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151 : Int) * (1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 : Int) = (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151 : Int) * 1 * 2537892939259088686012464626407114581062269881591998873983588884955439102830576986799104067771046185045465104528350235919393640925582606713749864644753122918400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2)))) = N3.frac (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151) (1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G039082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G039082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G039082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G039082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((366905715113 : Int) * 1099511627776 - (733811430225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G039082P08LogUp - q11EdgeS001G039082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733811430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733811430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733811430225 : Int) = (1 : Int) * 1099511627776 * (733811430225 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082P08LogUp - q11EdgeS001G039082P08LogDown) / q11EdgeS001G039082P08LogDown) = N3.frac (1) (733811430225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1101819410650567455528507119873215226052443252050738252270019208971979525816757726779884836477416880369470750856400083923221540972648335016 : Int) * 1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 - (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151 : Int) * 2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465) * (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) = (-118531411533593358404362224767624707103876572759811843284816784714952311694824250820289482795101982845316236334993960279926860867834269208402146526373828660904361 : Int) * 2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 * 1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) = N3.frac (-118531411533593358404362224767624707103876572759811843284816784714952311694824250820289482795101982845316236334993960279926860867834269208402146526373828660904361) (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-118531411533593358404362224767624707103876572759811843284816784714952311694824250820289482795101982845316236334993960279926860867834269208402146526373828660904361 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200) * (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 : Int) = (1614541792036271864615607882965059014513709108349149788980491905575107584680670709410344496805147264630648947034884045117922419974072361638883837176545480165950969101313024443 : Int) * 293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) + ((q11EdgeS001G039082P08LogK : Rat) * L2.lo)) = N3.frac (1614541792036271864615607882965059014513709108349149788980491905575107584680670709410344496805147264630648947034884045117922419974072361638883837176545480165950969101313024443) (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1101819410650567455528507119873215226052443252050738252270019208971979525816757726779884836477416880369470750856400083923221540972648335016 : Int) * 1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 + (2092317243648338634734402028276411118261920125817548483998036688514570327465827669384586024133755933839304388855918765088450303393196448170828460263151 : Int) * 2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465) * (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) = (-118531410566942791838829775520330970040174636122804745157109385107859361601092759531077099539423239695520994901235332628492391396970229040745387471451080019328599 : Int) * 2724785040453483460349780663472200942578708978663828538475037533091291540390146140191213834885230968185892266873218442431862965502655673465 * 1268946469629544343006232313203557290531134940795999436991794442477719551415288493399552033885523092522732552264175117959696820462791303356874932322376561459200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) = N3.frac (-118531410566942791838829775520330970040174636122804745157109385107859361601092759531077099539423239695520994901235332628492391396970229040745387471451080019328599) (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733811430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-118531410566942791838829775520330970040174636122804745157109385107859361601092759531077099539423239695520994901235332628492391396970229040745387471451080019328599 : Int) * 733811430225 + (1 : Int) * 293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200) * (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) = (-118531410566543334127473948372504479307958784266471401448291884765215248059392506007505826468394951026255934688439093311677892328775791574456321408306767528640087 : Int) * 293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 * 733811430225 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) + ((q11EdgeS001G039082P08LogUp - q11EdgeS001G039082P08LogDown) / q11EdgeS001G039082P08LogDown)) = N3.frac (-118531410566543334127473948372504479307958784266471401448291884765215248059392506007505826468394951026255934688439093311677892328775791574456321408306767528640087) (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-118531410566543334127473948372504479307958784266471401448291884765215248059392506007505826468394951026255934688439093311677892328775791574456321408306767528640087 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200) * (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 : Int) = (1614541810481287281279376709060728809343120198392989502470741389085333634206443745012837964957841269853648484815310505434041037196505491639847335932839080693518109859187875397 : Int) * 293126634484424743234439664350021734112692171323875869945104516212353216376931641975296519827555834372751219573024452248689965526904791075438109366468985697075200 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) + ((q11EdgeS001G039082P08LogUp - q11EdgeS001G039082P08LogDown) / q11EdgeS001G039082P08LogDown)) + ((q11EdgeS001G039082P08LogK : Rat) * L2.hi)) = N3.frac (1614541810481287281279376709060728809343120198392989502470741389085333634206443745012837964957841269853648484815310505434041037196505491639847335932839080693518109859187875397) (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317514639261 : Int) * 5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 ≤ (1614541792036271864615607882965059014513709108349149788980491905575107584680670709410344496805147264630648947034884045117922419974072361638883837176545480165950969101313024443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2699931530599859339574247126568848082351781786690720832046037660491236289402653447202097625636781187746711863674382972881242356486891597827610267796848903589363364232605728768 rfl
  have hInt115 : (1614541792036271864615607882965059014513709108349149788980491905575107584680670709410344496805147264630648947034884045117922419974072361638883837176545480165950969101313024443 : Int) * 1099511627776 < ((317514639261 : Int)+1) * 5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2891015324648110158763301403056505427793256271091945754736503923759275192396122072651427914286998001797035457893618817140462613432404496598318026699095800410636635767394271231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) + ((q11EdgeS001G039082P08LogK : Rat) * L2.lo))) = N3.frac (317514639261) 1099511627776 := root129_rdn_cert (317514639261 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317514642889 : Int)-1) * 5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 < (1614541810481287281279376709060728809343120198392989502470741389085333634206443745012837964957841269853648484815310505434041037196505491639847335932839080693518109859187875397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4844612675609826132700292993293402639867456789856686490439625639686795045270236991441165724466928370827483990169338916693035089869954080878214371642646791410455027158532227071 rfl
  have hInt119 : (1614541810481287281279376709060728809343120198392989502470741389085333634206443745012837964957841269853648484815310505434041037196505491639847335932839080693518109859187875397 : Int) * 1099511627776 ≤ (317514642889 : Int) * 5590946855247969498337548529625353510145038057782666586782541584250511481798775519853525539923779189543747321568001790021704969919296094425928294495944704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746334179638143365637255536331950870277581267925980096342915944563716436528538528412359815456850818716263331398662873328669880049342013547713922853297912589544972841467772928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) + ((q11EdgeS001G039082P08LogUp - q11EdgeS001G039082P08LogDown) / q11EdgeS001G039082P08LogDown)) + ((q11EdgeS001G039082P08LogK : Rat) * L2.hi))) = N3.frac (317514642889) 1099511627776 := root129_rup_cert (317514642889 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082P08LogPositive.lo = N3.frac (317514639261) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082P08LogPositive.hi = N3.frac (317514642889) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317514639261 : Int) * 1099511627776 = (317514639261 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) + ((q11EdgeS001G039082P08LogK : Rat) * L2.lo))) = q11EdgeS001G039082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317514642889 : Int) * 1099511627776 = (317514642889 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082P08LogY * q11EdgeS001G039082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082P08LogY) * q11EdgeS001G039082P08LogP6) / ((1 : Rat) - (q11EdgeS001G039082P08LogY ^ 2))))) + ((q11EdgeS001G039082P08LogUp - q11EdgeS001G039082P08LogDown) / q11EdgeS001G039082P08LogDown)) + ((q11EdgeS001G039082P08LogK : Rat) * L2.hi))) = q11EdgeS001G039082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082P08LogValue : QI := ⟨((317514639261 : Rat) / 1099511627776), ((317514642889 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082P08LogValue_exact : logI q11EdgeS001G039082P08LogArgument = q11EdgeS001G039082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082P08LogArgument q11EdgeS001G039082P08LogK q11EdgeS001G039082P08LogPositive q11EdgeS001G039082P08LogValue q11EdgeS001G039082P08LogK_exact q11EdgeS001G039082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P08LogArgument = N3.frac (33619101481139722053753454021556259574794721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (33619101481139722053753454021556259574794721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33619101481139722053753454021556259574794720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P08LogPositive.lo = N3.frac (317514639261) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082P08LogPositive.hi = N3.frac (317514642889) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082P08LogValue.lo = N3.frac (317514639261) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082P08LogValue.hi = N3.frac (317514642889) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317514639261 : Int) * 1099511627776 = (317514639261 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082P08LogPositive.lo = q11EdgeS001G039082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317514642889 : Int) * 1099511627776 = (317514642889 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082P08LogPositive.hi = q11EdgeS001G039082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082P08AtanMagnitude : Rat := ((5755905342390843159439 : Rat) / 699038747550000000000)
def q11EdgeS001G039082P08AtanReduced : Rat := ((699038747550000000000 : Rat) / 5755905342390843159439)
def q11EdgeS001G039082P08AtanRatio : Rat := ((699038747550000000000 : Rat) / 5755905342390843159439)
def q11EdgeS001G039082P08AtanDown : Rat := ((33383159793 : Rat) / 274877906944)
def q11EdgeS001G039082P08AtanUp : Rat := ((133532639173 : Rat) / 1099511627776)
def q11EdgeS001G039082P08AtanIndex : Nat := 0
theorem q11EdgeS001G039082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082P08AtanArgument = q11EdgeS001G039082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082P08AtanArgument = N3.frac (5755905342390843159439) (699038747550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (0 : Int) * 699038747550000000000 ≤ (5755905342390843159439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5755905342390843159439 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082P08AtanMagnitude = N3.frac (5755905342390843159439) (699038747550000000000) := rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5755905342390843159439 : Int) * 699038747550000000000 = (5755905342390843159439 : Int) * 699038747550000000000 := rfl
  have hBridge11 : q11EdgeS001G039082P08AtanArgument = q11EdgeS001G039082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082P08AtanMagnitude = q11EdgeS001G039082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G039082P08AtanMagnitude = N3.frac (5755905342390843159439) (699038747550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (1 : Int) * 699038747550000000000 < (5755905342390843159439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5056866594840843159438 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 699038747550000000000 * (5755905342390843159439 : Int) = (699038747550000000000 : Int) * 1 * (5755905342390843159439 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082P08AtanMagnitude) = N3.frac (699038747550000000000) (5755905342390843159439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082P08AtanReduced = N3.frac (699038747550000000000) (5755905342390843159439) := rfl
  have hInt14 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (699038747550000000000 : Int) * 5755905342390843159439 = (699038747550000000000 : Int) * 5755905342390843159439 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082P08AtanMagnitude) = q11EdgeS001G039082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082P08AtanIndex_exact : atIdx q11EdgeS001G039082P08AtanReduced = q11EdgeS001G039082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G039082P08AtanReduced = N3.frac (699038747550000000000) (5755905342390843159439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5755905342390843159439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5755905342390843159438 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (699038747550000000000 : Int) * 8 < (1 : Int) * 5755905342390843159439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163595361990843159438 rfl
  have hBridge13 : q11EdgeS001G039082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G039082P08AtanIndex]
theorem q11EdgeS001G039082P08AtanRatio_exact : (q11EdgeS001G039082P08AtanReduced - (q11EdgeS001G039082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082P08AtanReduced * ((q11EdgeS001G039082P08AtanIndex : Rat) / 4)) = q11EdgeS001G039082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G039082P08AtanReduced = N3.frac (699038747550000000000) (5755905342390843159439) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G039082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G039082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G039082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((699038747550000000000 : Int) * 1 - (0 : Int) * 5755905342390843159439) * (5755905342390843159439 : Int) = (699038747550000000000 : Int) * 5755905342390843159439 * 1 := rfl
  have hBridge16 : (q11EdgeS001G039082P08AtanReduced - ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (699038747550000000000) (5755905342390843159439) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699038747550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5755905342390843159439 * 1 := rfl
  have hBridge22 : (q11EdgeS001G039082P08AtanReduced * ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082P08AtanReduced * ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (699038747550000000000 : Int) * 1 * (5755905342390843159439 : Int) = (699038747550000000000 : Int) * 5755905342390843159439 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P08AtanReduced - ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P08AtanReduced * ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (699038747550000000000) (5755905342390843159439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082P08AtanRatio = N3.frac (699038747550000000000) (5755905342390843159439) := rfl
  have hInt35 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5755905342390843159439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (699038747550000000000 : Int) * 5755905342390843159439 = (699038747550000000000 : Int) * 5755905342390843159439 := rfl
  have hBridge38 : ((q11EdgeS001G039082P08AtanReduced - ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082P08AtanReduced * ((q11EdgeS001G039082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082P08AtanDown_exact : rdn q11EdgeS001G039082P08AtanRatio = q11EdgeS001G039082P08AtanDown := by
  have hBridge1 : q11EdgeS001G039082P08AtanRatio = N3.frac (699038747550000000000) (5755905342390843159439) := rfl
  have hInt2 : 0 < (5755905342390843159439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (133532639172 : Int) * 5755905342390843159439 ≤ (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3533256542587547055492 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 < ((133532639172 : Int)+1) * 5755905342390843159439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222648799803296103946 rfl
  have hBridge5 : (rdn q11EdgeS001G039082P08AtanRatio) = N3.frac (133532639172) 1099511627776 := root129_rdn_cert (133532639172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133532639172 : Int) * 274877906944 = (33383159793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082P08AtanRatio) = q11EdgeS001G039082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082P08AtanUp_exact : rup q11EdgeS001G039082P08AtanRatio = q11EdgeS001G039082P08AtanUp := by
  have hBridge1 : q11EdgeS001G039082P08AtanRatio = N3.frac (699038747550000000000) (5755905342390843159439) := rfl
  have hInt2 : 0 < (5755905342390843159439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((133532639173 : Int)-1) * 5755905342390843159439 < (699038747550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3533256542587547055491 rfl
  have hInt4 : (699038747550000000000 : Int) * 1099511627776 ≤ (133532639173 : Int) * 5755905342390843159439 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2222648799803296103947 rfl
  have hBridge5 : (rup q11EdgeS001G039082P08AtanRatio) = N3.frac (133532639173) 1099511627776 := root129_rup_cert (133532639173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082P08AtanUp = N3.frac (133532639173) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133532639173 : Int) * 1099511627776 = (133532639173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082P08AtanRatio) = q11EdgeS001G039082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082P08AtanH0 : Rat := ((943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G039082P08AtanH1 : Rat := ((12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G039082P08AtanH2 : Rat := ((32868693566219110782813563997831151163657171244799509347721187233566717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G039082P08AtanH3 : Rat := ((62087177205918951261542358993092628497277388871 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G039082P08AtanH4 : Rat := ((821106582765172811384855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G039082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082P08AtanP1 : Rat := ((1114435357764971802849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G039082P08AtanP2 : Rat := ((1241966166636740697991099723340049324516801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G039082P08AtanP3 : Rat := ((1384091009247806706651709489626651289285072630593158916760166049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G039082P08AtanP4 : Rat := ((1542479959070360363245778767518796414896421292529068425686104702996578637652131273601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G039082P08AtanP5 : Rat := ((1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G039082P08AtanP6 : Rat := ((1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G039082P08AtanH6_exact : hsum (-q11EdgeS001G039082P08AtanDown ^ 2) 6 0 = q11EdgeS001G039082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge8 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (-1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082P08AtanH5_exact : hsum (-q11EdgeS001G039082P08AtanDown ^ 2) 5 1 = q11EdgeS001G039082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge8 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (-1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1114435357764971802849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH6)) = q11EdgeS001G039082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P08AtanDown ^ 2) 5 0 q11EdgeS001G039082P08AtanH6 q11EdgeS001G039082P08AtanH5 q11EdgeS001G039082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cac59cbdbfea9229 : q11EdgeS001G039082P08AtanH4 = N3.frac (821106582765172811384855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanH4_exact : hsum (-q11EdgeS001G039082P08AtanDown ^ 2) 4 2 = q11EdgeS001G039082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge8 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (-1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P08AtanH4 = N3.frac (821106582765172811384855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cac59cbdbfea9229
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1114435357764971802849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1114435357764971802849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH5) = N3.frac (-1114435357764971802849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1114435357764971802849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821106582765172811384855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH5)) = N3.frac (821106582765172811384855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821106582765172811384855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821106582765172811384855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH5)) = q11EdgeS001G039082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P08AtanDown ^ 2) 4 1 q11EdgeS001G039082P08AtanH5 q11EdgeS001G039082P08AtanH4 q11EdgeS001G039082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ea9085d790606e60 : q11EdgeS001G039082P08AtanH3 = N3.frac (62087177205918951261542358993092628497277388871) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanH3_exact : hsum (-q11EdgeS001G039082P08AtanDown ^ 2) 3 3 = q11EdgeS001G039082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge8 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (-1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P08AtanH3 = N3.frac (62087177205918951261542358993092628497277388871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ea9085d790606e60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P08AtanH4 = N3.frac (821106582765172811384855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cac59cbdbfea9229
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1114435357764971802849 : Int) * (821106582765172811384855 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-101674467591897643574603380383593929080494655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH4) = N3.frac (-101674467591897643574603380383593929080494655) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-101674467591897643574603380383593929080494655 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62087177205918951261542358993092628497277388871 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH4)) = N3.frac (62087177205918951261542358993092628497277388871) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62087177205918951261542358993092628497277388871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62087177205918951261542358993092628497277388871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH4)) = q11EdgeS001G039082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P08AtanDown ^ 2) 3 2 q11EdgeS001G039082P08AtanH4 q11EdgeS001G039082P08AtanH3 q11EdgeS001G039082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d5556e7ea03a246 : q11EdgeS001G039082P08AtanH2 = N3.frac (32868693566219110782813563997831151163657171244799509347721187233566717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanH2_exact : hsum (-q11EdgeS001G039082P08AtanDown ^ 2) 2 4 = q11EdgeS001G039082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge8 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (-1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P08AtanH2 = N3.frac (32868693566219110782813563997831151163657171244799509347721187233566717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0d5556e7ea03a246
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P08AtanH3 = N3.frac (62087177205918951261542358993092628497277388871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ea9085d790606e60
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1114435357764971802849 : Int) * (62087177205918951261542358993092628497277388871 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-69192145542095488843239717875406765252758136754095189799692118693479 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH3) = N3.frac (-69192145542095488843239717875406765252758136754095189799692118693479) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-69192145542095488843239717875406765252758136754095189799692118693479 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32868693566219110782813563997831151163657171244799509347721187233566717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH3)) = N3.frac (32868693566219110782813563997831151163657171244799509347721187233566717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32868693566219110782813563997831151163657171244799509347721187233566717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32868693566219110782813563997831151163657171244799509347721187233566717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH3)) = q11EdgeS001G039082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P08AtanDown ^ 2) 2 3 q11EdgeS001G039082P08AtanH3 q11EdgeS001G039082P08AtanH2 q11EdgeS001G039082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8386ac025d4d105b : q11EdgeS001G039082P08AtanH1 = N3.frac (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanH1_exact : hsum (-q11EdgeS001G039082P08AtanDown ^ 2) 1 5 = q11EdgeS001G039082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge8 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (-1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P08AtanH1 = N3.frac (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8386ac025d4d105b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P08AtanH2 = N3.frac (32868693566219110782813563997831151163657171244799509347721187233566717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0d5556e7ea03a246
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1114435357764971802849 : Int) * (32868693566219110782813563997831151163657171244799509347721187233566717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-36630034273736621640109343998451853908863180693364146128654300612380671271069183352012176733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH2) = N3.frac (-36630034273736621640109343998451853908863180693364146128654300612380671271069183352012176733) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-36630034273736621640109343998451853908863180693364146128654300612380671271069183352012176733 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH2)) = N3.frac (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH2)) = q11EdgeS001G039082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P08AtanDown ^ 2) 1 4 q11EdgeS001G039082P08AtanH2 q11EdgeS001G039082P08AtanH1 q11EdgeS001G039082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cef12ede43e15e8 : q11EdgeS001G039082P08AtanH0 = N3.frac (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanH0_exact : hsum (-q11EdgeS001G039082P08AtanDown ^ 2) 0 6 = q11EdgeS001G039082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge8 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (-1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082P08AtanH0 = N3.frac (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6cef12ede43e15e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082P08AtanH1 = N3.frac (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8386ac025d4d105b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1114435357764971802849 : Int) * (12438251511399224426493297408606413910350455762902074865532662266185846792728946560033691305961 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4620542424358965308742180646594133185449188140302660388388880456635514367753669905262211792401330970526107810160963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH1) = N3.frac (-4620542424358965308742180646594133185449188140302660388388880456635514367753669905262211792401330970526107810160963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4620542424358965308742180646594133185449188140302660388388880456635514367753669905262211792401330970526107810160963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH1)) = N3.frac (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082P08AtanDown ^ 2)) * q11EdgeS001G039082P08AtanH1)) = q11EdgeS001G039082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082P08AtanDown ^ 2) 0 5 q11EdgeS001G039082P08AtanH1 q11EdgeS001G039082P08AtanH0 q11EdgeS001G039082P08AtanH1_exact hBridge33
theorem q11EdgeS001G039082P08AtanP0_exact : (q11EdgeS001G039082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b49262fbc89f48c7 : q11EdgeS001G039082P08AtanP1 = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanP1_exact : (q11EdgeS001G039082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G039082P08AtanP1 = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b49262fbc89f48c7
  have hBridge2 : q11EdgeS001G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge10 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1114435357764971802849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08AtanP0 * (q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1114435357764971802849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1114435357764971802849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P08AtanP0 * (q11EdgeS001G039082P08AtanDown ^ 2)) = q11EdgeS001G039082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08AtanDown ^ 2) 0 q11EdgeS001G039082P08AtanP0 q11EdgeS001G039082P08AtanP1 q11EdgeS001G039082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_16349fea6c5ac41d : q11EdgeS001G039082P08AtanP2 = N3.frac (1241966166636740697991099723340049324516801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanP2_exact : (q11EdgeS001G039082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G039082P08AtanP2 = N3.frac (1241966166636740697991099723340049324516801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16349fea6c5ac41d
  have hBridge2 : q11EdgeS001G039082P08AtanP1 = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b49262fbc89f48c7
  have hBridge3 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge10 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1114435357764971802849 : Int) * (1114435357764971802849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1241966166636740697991099723340049324516801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08AtanP1 * (q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (1241966166636740697991099723340049324516801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1241966166636740697991099723340049324516801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1241966166636740697991099723340049324516801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P08AtanP1 * (q11EdgeS001G039082P08AtanDown ^ 2)) = q11EdgeS001G039082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08AtanDown ^ 2) 1 q11EdgeS001G039082P08AtanP1 q11EdgeS001G039082P08AtanP2 q11EdgeS001G039082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07bd5d0c31c3d73c : q11EdgeS001G039082P08AtanP3 = N3.frac (1384091009247806706651709489626651289285072630593158916760166049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanP3_exact : (q11EdgeS001G039082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G039082P08AtanP3 = N3.frac (1384091009247806706651709489626651289285072630593158916760166049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07bd5d0c31c3d73c
  have hBridge2 : q11EdgeS001G039082P08AtanP2 = N3.frac (1241966166636740697991099723340049324516801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16349fea6c5ac41d
  have hBridge3 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge10 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1241966166636740697991099723340049324516801 : Int) * (1114435357764971802849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1384091009247806706651709489626651289285072630593158916760166049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08AtanP2 * (q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (1384091009247806706651709489626651289285072630593158916760166049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1384091009247806706651709489626651289285072630593158916760166049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1384091009247806706651709489626651289285072630593158916760166049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P08AtanP2 * (q11EdgeS001G039082P08AtanDown ^ 2)) = q11EdgeS001G039082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08AtanDown ^ 2) 2 q11EdgeS001G039082P08AtanP2 q11EdgeS001G039082P08AtanP3 q11EdgeS001G039082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18c25504546d3674 : q11EdgeS001G039082P08AtanP4 = N3.frac (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanP4_exact : (q11EdgeS001G039082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G039082P08AtanP4 = N3.frac (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18c25504546d3674
  have hBridge2 : q11EdgeS001G039082P08AtanP3 = N3.frac (1384091009247806706651709489626651289285072630593158916760166049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07bd5d0c31c3d73c
  have hBridge3 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge10 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1384091009247806706651709489626651289285072630593158916760166049 : Int) * (1114435357764971802849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08AtanP3 * (q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P08AtanP3 * (q11EdgeS001G039082P08AtanDown ^ 2)) = q11EdgeS001G039082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08AtanDown ^ 2) 3 q11EdgeS001G039082P08AtanP3 q11EdgeS001G039082P08AtanP4 q11EdgeS001G039082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5b13de7da9e5b15 : q11EdgeS001G039082P08AtanP5 = N3.frac (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanP5_exact : (q11EdgeS001G039082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G039082P08AtanP5 = N3.frac (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5b13de7da9e5b15
  have hBridge2 : q11EdgeS001G039082P08AtanP4 = N3.frac (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_18c25504546d3674
  have hBridge3 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge10 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1542479959070360363245778767518796414896421292529068425686104702996578637652131273601 : Int) * (1114435357764971802849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08AtanP4 * (q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P08AtanP4 * (q11EdgeS001G039082P08AtanDown ^ 2)) = q11EdgeS001G039082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08AtanDown ^ 2) 4 q11EdgeS001G039082P08AtanP4 q11EdgeS001G039082P08AtanP5 q11EdgeS001G039082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_380519578af64775 : q11EdgeS001G039082P08AtanP6 = N3.frac (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanP6_exact : (q11EdgeS001G039082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G039082P08AtanP6 = N3.frac (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_380519578af64775
  have hBridge2 : q11EdgeS001G039082P08AtanP5 = N3.frac (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5b13de7da9e5b15
  have hBridge3 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33383159793 : Int) * (33383159793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1114435357764971802849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082P08AtanDown ^ 2) = (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanDown) := pow_two q11EdgeS001G039082P08AtanDown
  have hBridge10 : (q11EdgeS001G039082P08AtanDown ^ 2) = N3.frac (1114435357764971802849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1718994205031876114680964436635063787923272317159946999601114352958952778249897010829946283430771450289249 : Int) * (1114435357764971802849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082P08AtanP5 * (q11EdgeS001G039082P08AtanDown ^ 2)) = N3.frac (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082P08AtanP5 * (q11EdgeS001G039082P08AtanDown ^ 2)) = q11EdgeS001G039082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082P08AtanDown ^ 2) 5 q11EdgeS001G039082P08AtanP5 q11EdgeS001G039082P08AtanP6 q11EdgeS001G039082P08AtanP5_exact hBridge19
def q11EdgeS001G039082P08AtanSeries : QI := ⟨((30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Rat) / (5005 * 2 ^ 494)), ((30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G039082P08AtanShifted : QI := ⟨((30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Rat) / (5005 * 2 ^ 494)), ((30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G039082P08AtanPositive : QI := ⟨((7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G039082P08AtanValue : QI := ⟨((797113473849 : Rat) / 549755813888), ((398556736925 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_33274e95ee768a1a : q11EdgeS001G039082P08AtanSeries.lo = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e3743d568b14fea : q11EdgeS001G039082P08AtanSeries.hi = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanSeries_exact : atser q11EdgeS001G039082P08AtanRatio = q11EdgeS001G039082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082P08AtanRatio q11EdgeS001G039082P08AtanDown q11EdgeS001G039082P08AtanUp q11EdgeS001G039082P08AtanH0 q11EdgeS001G039082P08AtanP6 q11EdgeS001G039082P08AtanSeries
    q11EdgeS001G039082P08AtanDown_exact q11EdgeS001G039082P08AtanUp_exact q11EdgeS001G039082P08AtanH0_exact q11EdgeS001G039082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P08AtanDown = N3.frac (33383159793) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G039082P08AtanUp = N3.frac (133532639173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082P08AtanH0 = N3.frac (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6cef12ede43e15e8
  have hBridge7 : q11EdgeS001G039082P08AtanP6 = N3.frac (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_380519578af64775
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (33383159793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33383159793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33383159793 : Int) * (943490231676383190736722221763111573999282038055272150059116929583027165758897960431893569965766951636383378206596797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (31496685167187290320663195322171935867705776343673857151526174856741724735189188724679694339736423686275889147279974640972983021 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanH0) = N3.frac (31496685167187290320663195322171935867705776343673857151526174856741724735189188724679694339736423686275889147279974640972983021) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33383159793 : Int) * (1915707921880612150354471362006020032766822642318143378742965107315787276227486034950385084089155052182371335787538190052270401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (63952383672856436483940659069889315781813936177397064355661323652146319953898396523424688089032004965357355680258246896604945819027186993 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanP6) = N3.frac (63952383672856436483940659069889315781813936177397064355661323652146319953898396523424688089032004965357355680258246896604945819027186993) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63952383672856436483940659069889315781813936177397064355661323652146319953898396523424688089032004965357355680258246896604945819027186993 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (63952383672856436483940659069889315781813936177397064355661323652146319953898396523424688089032004965357355680258246896604945819027186993 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanP6) / (13 : Rat)) = N3.frac (63952383672856436483940659069889315781813936177397064355661323652146319953898396523424688089032004965357355680258246896604945819027186993) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31496685167187290320663195322171935867705776343673857151526174856741724735189188724679694339736423686275889147279974640972983021 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (63952383672856436483940659069889315781813936177397064355661323652146319953898396523424688089032004965357355680258246896604945819027186993 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanH0) - ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanP6) / (13 : Rat))) = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31496685167187290320663195322171935867705776343673857151526174856741724735189188724679694339736423686275889147279974640972983021 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (63952383672856436483940659069889315781813936177397064355661323652146319953898396523424688089032004965357355680258246896604945819027186993 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30937689193869357313878572805197671028306654383533216389007873426295422417286601325591339443952904225075532033796033303938715352196102770421631395360433 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanH0) + ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanP6) / (13 : Rat))) = N3.frac (30937689193869357313878572805197671028306654383533216389007873426295422417286601325591339443952904225075532033796033303938715352196102770421631395360433) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((133532639173 : Int) * 274877906944 - (33383159793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G039082P08AtanUp - q11EdgeS001G039082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((30937689193869357313878572805197671028306654383533216389007873426295422417286601325591339443952904225075532033796033303938715352196102770421631395360433 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanH0) + ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P08AtanUp - q11EdgeS001G039082P08AtanDown)) = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082P08AtanSeries.lo = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33274e95ee768a1a
  have hBridge52 : q11EdgeS001G039082P08AtanSeries.hi = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e3743d568b14fea
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanH0) - ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanP6) / (13 : Rat))) = q11EdgeS001G039082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanH0) + ((q11EdgeS001G039082P08AtanDown * q11EdgeS001G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G039082P08AtanUp - q11EdgeS001G039082P08AtanDown)) = q11EdgeS001G039082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2350a204c8e4c2d9 : q11EdgeS001G039082P08AtanShifted.lo = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02fa452d75f92fa6 : q11EdgeS001G039082P08AtanShifted.hi = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanShifted_exact : atanS q11EdgeS001G039082P08AtanReduced = q11EdgeS001G039082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082P08AtanReduced q11EdgeS001G039082P08AtanRatio q11EdgeS001G039082P08AtanIndex q11EdgeS001G039082P08AtanSeries q11EdgeS001G039082P08AtanShifted
    q11EdgeS001G039082P08AtanIndex_exact q11EdgeS001G039082P08AtanRatio_exact q11EdgeS001G039082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P08AtanSeries.lo = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33274e95ee768a1a
  have hBridge5 : q11EdgeS001G039082P08AtanSeries.hi = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e3743d568b14fea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G039082P08AtanSeries.lo) = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G039082P08AtanSeries.hi) = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G039082P08AtanShifted.lo = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2350a204c8e4c2d9
  have hBridge17 : q11EdgeS001G039082P08AtanShifted.hi = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02fa452d75f92fa6
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G039082P08AtanSeries.lo) = q11EdgeS001G039082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G039082P08AtanSeries.hi) = q11EdgeS001G039082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G039082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_839a1b468b930e71 : q11EdgeS001G039082P08AtanPositive.lo = N3.frac (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf2930a4d0800b56 : q11EdgeS001G039082P08AtanPositive.hi = N3.frac (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082P08AtanPositive_exact : atanP q11EdgeS001G039082P08AtanMagnitude = q11EdgeS001G039082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082P08AtanMagnitude q11EdgeS001G039082P08AtanReduced q11EdgeS001G039082P08AtanShifted q11EdgeS001G039082P08AtanPositive
    q11EdgeS001G039082P08AtanReduced_exact q11EdgeS001G039082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P08AtanMagnitude = N3.frac (5755905342390843159439) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (1 : Int) * 699038747550000000000 < (5755905342390843159439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5056866594840843159438 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082P08AtanShifted.lo = N3.frac (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2350a204c8e4c2d9
  have hBridge24 : q11EdgeS001G039082P08AtanShifted.hi = N3.frac (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02fa452d75f92fa6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (30937689194102178294044941604378430430449339995977374789663235147364789357888143702359823066752749742440164779116456754859634534311772574015309241970353 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P08AtanShifted.hi) = N3.frac (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (30937689193820113978450473349105036720822839610381219658151277686741563198074448659226837678629867215246977389972708140064916502085716962140980461375823 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P08AtanShifted.lo) = N3.frac (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082P08AtanPositive.lo = N3.frac (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_839a1b468b930e71
  have hBridge46 : q11EdgeS001G039082P08AtanPositive.hi = N3.frac (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cf2930a4d0800b56
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082P08AtanShifted.hi) = q11EdgeS001G039082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082P08AtanShifted.lo) = q11EdgeS001G039082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082P08AtanValue_exact : atanI q11EdgeS001G039082P08AtanArgument = q11EdgeS001G039082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082P08AtanArgument q11EdgeS001G039082P08AtanMagnitude q11EdgeS001G039082P08AtanPositive q11EdgeS001G039082P08AtanValue
    q11EdgeS001G039082P08AtanMagnitude_exact q11EdgeS001G039082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P08AtanArgument = N3.frac (5755905342390843159439) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (0 : Int) * 699038747550000000000 ≤ (5755905342390843159439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5755905342390843159439 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082P08AtanPositive.lo = N3.frac (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_839a1b468b930e71
  have hBridge10 : q11EdgeS001G039082P08AtanPositive.hi = N3.frac (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cf2930a4d0800b56
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1594226947698 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3151549019973046089452448771522584555466637492640853273299407341353336984547657445143908811582543885388291257164495071458008191838937648109611815725709442032894738432 rfl
  have hInt13 : (7079496013085117426261630320367945851264910840380069206159373118541109988149783536908586866012854366276702395651322333458501188716416224884927921706147528801853431507 : Int) * 1099511627776 < ((1594226947698 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1731060822005560509942830645700789619618279289871078167341242840810721000700132220075507452740199025753875552292579974664403407621949185627257662674290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G039082P08AtanPositive.lo) = N3.frac (1594226947698) 1099511627776 := root129_rdn_cert (1594226947698 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1594226947700 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4184256640612573870633330396952753793327303920948258330093928576447950880595105094858526971499626514352172060082588912614311451721989596576057155958469607343075098623 rfl
  have hInt17 : (7079496013090497376153186395076675281616518668771044382613257584438823342554023146521742234905670511242684185170410501268810984254829674988020921105782933734697935149 : Int) * 1099511627776 ≤ (1594226947700 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 698353201366032728761949020270620381757612861563673110546721605716107104652684570360889292823116396789994749374486133508100147738897237160812322441530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G039082P08AtanPositive.hi) = N3.frac (1594226947700) 1099511627776 := root129_rup_cert (1594226947700 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082P08AtanValue.lo = N3.frac (797113473849) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G039082P08AtanValue.hi = N3.frac (398556736925) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1594226947698 : Int) * 549755813888 = (797113473849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082P08AtanPositive.lo) = q11EdgeS001G039082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1594226947700 : Int) * 274877906944 = (398556736925 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082P08AtanPositive.hi) = q11EdgeS001G039082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082P08 : EV := ⟨⟨((-428449683809 : Rat) / 549755813888), ((-26778105173 : Rat) / 34359738368)⟩, ⟨((317514639261 : Rat) / 2199023255552), ((317514642889 : Rat) / 2199023255552)⟩, ⟨((797113473849 : Rat) / 549755813888), ((398556736925 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G039082P08AtU_exact : edge q11EdgeS001G039082P08U q11EdgeS001G039082Y = q11EdgeS001G039082P08 := by
  refine q11Edge082_exact q11EdgeS001G039082P08U q11EdgeS001G039082Y q11EdgeS001G039082P08LogArgument q11EdgeS001G039082P08AtanArgument q11EdgeS001G039082P08LogValue q11EdgeS001G039082P08AtanValue q11EdgeS001G039082P08
    q11EdgeS001G039082P08LogArgument_exact q11EdgeS001G039082P08AtanArgument_exact q11EdgeS001G039082P08LogValue_exact q11EdgeS001G039082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082P08U = N3.frac (5755905342390843159439) (5018636378809567805000) := rfl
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
  have hInt17 : 0 < (5018636378809567805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018636378809567804999 rfl
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (5755905342390843159439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5755905342390843159439 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082P08LogValue.lo = N3.frac (317514639261) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082P08LogValue.hi = N3.frac (317514642889) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317514639261 : Int) * (2199023255552 : Int) = (317514639261 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.lo) = N3.frac (317514639261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317514642889 : Int) * (2199023255552 : Int) = (317514642889 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.hi) = N3.frac (317514642889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082P08AtanValue.lo = N3.frac (797113473849) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G039082P08AtanValue.hi = N3.frac (398556736925) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317514639261 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881508616291 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881508616291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5755905342390843159439 : Int) * (-1881508616291 : Int) * (11036098108161516100797186703360000 : Int) = (-10829785496263769898624875585820749 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10829785496263769898624875585820749) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (797113473849 : Int) * (4310975823500592226873901056 : Int) = (870645631897866621593671875 : Int) * 1003727275761913561 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.lo) = N3.frac (870645631897866621593671875) (4310975823500592226873901056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4310975823500592226873901056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10829785496263769898624875585820749 : Int) * 4310975823500592226873901056 + (870645631897866621593671875 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (-8600932678605231347345075585820749 : Int) * 11036098108161516100797186703360000 * 4310975823500592226873901056 := rfl
  have hBridge57 : ((q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.lo)) = N3.frac (-8600932678605231347345075585820749) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317514642889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881508612663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881508612663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5755905342390843159439 : Int) * (-1881508612663 : Int) * (11036098108161516100797186703360000 : Int) = (-10829785475381345316430896603376057 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10829785475381345316430896603376057) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (398556736925 : Int) * (2155487911750296113436950528 : Int) = (435322815949479434818359375 : Int) * 1003727275761913561 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.hi) = N3.frac (435322815949479434818359375) (2155487911750296113436950528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155487911750296113436950528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10829785475381345316430896603376057 : Int) * 2155487911750296113436950528 + (435322815949479434818359375 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (-8600932657720010610160896603376057 : Int) * 11036098108161516100797186703360000 * 2155487911750296113436950528 := rfl
  have hBridge77 : ((q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.hi)) = N3.frac (-8600932657720010610160896603376057) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-856899367618 : Int) * 11036098108161516100797186703360000 ≤ (-8600932678605231347345075585820749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8779543348788718439133637850955776 rfl
  have hInt80 : (-8600932678605231347345075585820749 : Int) * 1099511627776 < ((-856899367618 : Int)+1) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256554759372797661663548852404223 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.lo))) = N3.frac (-856899367618) 1099511627776 := root129_rdn_cert (-856899367618 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-856899365536 : Int)-1) * 11036098108161516100797186703360000 < (-8600932657720010610160896603376057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6202429467121036382078736969760767 rfl
  have hInt84 : (-8600932657720010610160896603376057 : Int) * 1099511627776 ≤ (-856899365536 : Int) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4833668641040479718718449733599232 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.hi))) = N3.frac (-856899365536) 1099511627776 := root129_rup_cert (-856899365536 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082P08.g.lo = N3.frac (-428449683809) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-856899367618 : Int) * 549755813888 = (-428449683809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.lo))) = q11EdgeS001G039082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082P08.g.hi = N3.frac (-26778105173) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-856899365536 : Int) * 34359738368 = (-26778105173 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082P08AtanValue.hi))) = q11EdgeS001G039082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082P08.l.lo = N3.frac (317514639261) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317514639261 : Int) * 2199023255552 = (317514639261 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.lo) = q11EdgeS001G039082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082P08.l.hi = N3.frac (317514642889) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317514642889 : Int) * 2199023255552 = (317514642889 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082P08LogValue.hi) = q11EdgeS001G039082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082P08.a.lo = N3.frac (797113473849) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (797113473849 : Int) * 549755813888 = (797113473849 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G039082P08AtanValue.lo = q11EdgeS001G039082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082P08.a.hi = N3.frac (398556736925) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (398556736925 : Int) * 274877906944 = (398556736925 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G039082P08AtanValue.hi = q11EdgeS001G039082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082P08_exact : edge (q11EdgeS001G039082X - pinnedEdge 8) q11EdgeS001G039082Y = q11EdgeS001G039082P08 := by
  rw [q11EdgeS001G039082P08U_exact]
  exact q11EdgeS001G039082P08AtU_exact

end Li2Lean.P0.Q11Data
end
